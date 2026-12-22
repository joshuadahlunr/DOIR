/// Schedule expression AST, unified pass and check registry, and `L-Bind` / `L-Sema` / `L-Lower` executor (`roadmap.md` Phase 12).
/// Parses declared schedule strings (`""`, `sequential(...)`, `parallel(...)`, `depth_first(...)` / `depthFirst(...)`, `breadth_first(...)` / `breadthFirst(...)`, `until_stable(...)` / `untilStable(...)`, and bare pass names), validates `L-Bind` signatures and level visibility, and runs both compiler-provided passes and user `bind_pass` DOIR functions through `doir.comptime.evaluate`.
///
/// Examples:
/// ---
/// static import fp.pointer;
/// ScheduleAst ast;
/// scope(exit) free(ast);
/// assert(parseSchedule("sequential(depth_first(my_pass), inline_functions)", ast));
/// assert(ast.root != fp.pointer.notFound);
/// assert(ast.nodes[ast.root].kind == NodeKind.sequential);
/// ---
module doir.passes;

static import diagnose;
static import doir.components.lowering;
static import doir.comptime;
static import doir.core.attributes;
static import doir.core.components.ast;
static import doir.core.components.semantics;
static import doir.core.components.types;
static import doir.core.diagnostics;
static import doir.core.evaluation;
static import doir.core.folding;
static import doir.core.host;
static import doir.core.limits;
static import doir.core.locations;
static import doir.core.positions;
static import doir.core.profile;
static import doir.core.resolution;
static import doir.core.strings;
static import doir.core.types;
static import doir.core.verify;
static import doir.query;
static import doir.tower;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;
static import ecrs.storage;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;

@nogc nothrow:


// --- public types and constants ----------------------------------------------

/// Maximum fixed-point iterations `until_stable` runs before failing with a non-convergence diagnostic.
enum size_t maxFixedPointIterations = 64;

/// Maximum nesting depth of a schedule expression AST.
enum size_t maxScheduleDepth = 64;

/// Kind of node inside a parsed schedule expression AST (`ScheduleAst`).
enum NodeKind : ubyte {
	empty, /// Empty schedule `""` (pass-through).
	pass, /// Bare pass name referring to a registered pass in `PassRegistry`.
	sequential, /// Runs child schedules in order (`sequential(a, b, ...)`).
	parallel, /// Runs independent child schedules (`parallel(a, b, ...)`).
	depthFirst, /// Walks the block tree depth-first, running its single child per entity (`depth_first(p)` / `depthFirst(p)`).
	breadthFirst, /// Walks the block tree breadth-first, running its single child per entity (`breadth_first(p)` / `breadthFirst(p)`).
	untilStable, /// Repeats its single child until neither `storeMutations` nor a nonzero pass return occurs (`until_stable(p)` / `untilStable(p)`).
}

/// One node inside a flat `ScheduleAst` pool.
struct ScheduleNode {
	NodeKind kind = NodeKind.empty; /// Node combinator or leaf pass kind.
	const(char)[] name; /// Borrowed slice into the parsed schedule string for `NodeKind.pass`.
	size_t firstChild = 0; /// Starting index in `ScheduleAst.children`.
	size_t childCount = 0; /// Number of child node indices in `ScheduleAst.children`.
}

/// Flat arena storing a parsed schedule expression; owned, freed by `free`.
struct ScheduleAst {
	fp.dynarray.DynamicArray!ScheduleNode nodes; /// Arena of parsed nodes; owned.
	fp.dynarray.DynamicArray!size_t children; /// Flat child index table referenced by `ScheduleNode.firstChild .. +childCount`; owned.
	size_t root = fp.pointer.notFound; /// Index of the root node in `nodes`, or `fp.pointer.notFound` on error.
	string errorMessage; /// Static diagnostic summary when parsing failed.
	size_t errorOffset = 0; /// Byte offset in the input string where parsing failed.
}

/// Category of an entry stored in `PassRegistry`.
enum PassKind : ubyte {
	compilerPass, /// Compiler-provided lowering or emission pass (`inline_functions`, `assign_registers`, ..., `write_object`, `jit_load_memory`).
	compilerCheck, /// Compiler-provided per-entity semantic check (`functionArity`, `function_arity`, `nameReuse`).
	boundFunction, /// User DOIR function registered via `compiler.levels.bind_pass(fn, name)`.
}

/// Execution outcome returned by a pass or schedule.
enum PassOutcome : ubyte {
	done, /// Completed without errors.
	pending, /// Waits for a feature or body not yet implemented.
	failed, /// Reported an error or hit allocation refusal.
}

/// Callback signature for compiler-provided lowering and emission passes.
alias CompilerPassFn = PassOutcome function(ref PassContext context, ref bool changed) @nogc nothrow;

/// Callback signature for compiler-provided per-entity semantic checks (`L-Sema`).
alias CompilerCheckFn = bool function(ref doir.query.QueryEngine engine, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId checkSite, ecrs.registry.EntityId entity) @nogc nothrow;

/// One registered pass or check in `PassRegistry`.
struct PassEntry {
	mixin ecrs.relation.Relates!("functionEntity", "site");
	fp.string.String name; /// Registered pass or check name; owned.
	PassKind kind = PassKind.compilerPass; /// Whether this entry is a compiler pass, compiler check, or user `bind_pass` function.
	size_t level = 0; /// Tower level index declaring `functionEntity` (`0` for compiler-provided entries).
	CompilerPassFn passHandler = null; /// Handler when `kind == PassKind.compilerPass`.
	CompilerCheckFn checkHandler = null; /// Handler when `kind == PassKind.compilerCheck`.
	bool imported = false; /// True when bound inside a frozen module imported via `std.import`.
}

/// Unified registry holding compiler-provided passes, built-in checks, and user `bind_pass` functions; owned, freed by `free`.
struct PassRegistry {
	fp.dynarray.DynamicArray!PassEntry entries; /// Registered entries; owned.
}

/// Execution context passed through `runSchedule` and compiler/user pass handlers.
struct PassContext {
	doir.query.QueryEngine* engine = null; /// Active build query engine.
	doir.core.evaluation.Evaluation* evaluation = null; /// Active evaluation owning store, strings, and diagnostics.
	const(doir.tower.Tower)* tower = null; /// Finished tower for `L-Bind` visibility validation.
	const(PassRegistry)* registry = null; /// Active pass registry for per-block `BlockPasses` dispatch (`OPT-Block`).
	doir.comptime.Host* comptime = null; /// Comptime host executing `bind_pass` user DOIR functions.
	void* driver = null; /// Opaque pointer to the build's emission pipeline state for compiler passes.
	ecrs.registry.EntityId program = ecrs.registry.invalidEntity; /// Active program root entity.
	ecrs.registry.EntityId target = ecrs.registry.invalidEntity; /// Active target backend root entity.
	ecrs.registry.EntityId activeRoot = ecrs.registry.invalidEntity; /// Root block being lowered on the current edge (permitted rewrite root).
	const(ecrs.registry.EntityId)[] loweredRoots; /// Detached `LoweredFunction.root` blocks populated by `inline_functions` for mid-pipeline IR passes.
	ecrs.registry.EntityId edgeSite = ecrs.registry.invalidEntity; /// `lower_to` edge entity for `L-Lower` diagnostics.
	size_t fromLevel = 0; /// Source level index of the active edge `F -> T`.
	size_t toLevel = 0; /// Destination level index of the active edge `F -> T`.
	size_t targetIndex = 0; /// Per-target component index.
	bool hasRuntimeCode = true; /// False when lowering a pure-comptime program across `std -> target` with no runtime statements or exports.
}


// --- lifecycle ---------------------------------------------------------------

/// Releases all buffers owned by `ast`.
///
/// Params:
///   ast = Schedule AST to free.
/// Examples:
/// ---
/// ScheduleAst ast;
/// free(ast);
/// assert(ast.nodes.isNull);
/// ---
void free(ref ScheduleAst ast) {
	fp.dynarray.free(ast.nodes);
	fp.dynarray.free(ast.children);
	ast = ScheduleAst.init;
}

/// Releases all entries and owned names in `registry`.
///
/// Params:
///   registry = Pass registry to free.
/// Examples:
/// ---
/// PassRegistry registry;
/// free(registry);
/// assert(registry.entries.isNull);
/// ---
void free(ref PassRegistry registry) {
	foreach (ref entry; fp.dynarray.slice(registry.entries)) fp.string.free(entry.name);
	fp.dynarray.free(registry.entries);
	registry = PassRegistry.init;
}


// --- schedule parser ---------------------------------------------------------

/// Parses a declared schedule string `text` into `ast`.
/// Empty or whitespace-only strings parse as `NodeKind.empty` (pass-through).
///
/// Params:
///   text = Declared schedule string (borrowed; must outlive `ast`).
///   ast = Receives the parsed flat AST arena.
///
/// Returns: True on valid schedule syntax, false on syntax error or allocation refusal.
/// Examples:
/// ---
/// ScheduleAst ast;
/// scope(exit) free(ast);
/// assert(parseSchedule("", ast));
/// assert(ast.nodes[ast.root].kind == NodeKind.empty);
/// assert(parseSchedule("until_stable(depth_first(my_pass))", ast));
/// assert(ast.nodes[ast.root].kind == NodeKind.untilStable);
/// assert(!parseSchedule("sequential(", ast));
/// ---
bool parseSchedule(const(char)[] text, ref ScheduleAst ast) {
	free(ast);
	auto parser = ScheduleParser(text, &ast, 0);
	skipSpace(parser);
	if (parser.pos == text.length) {
		immutable node = addNode(parser, NodeKind.empty, null, null);
		if (node == fp.pointer.notFound) return false;
		ast.root = node;
		return true;
	}
	immutable root = parseExpr(parser, 0);
	if (root == fp.pointer.notFound) return false;
	skipSpace(parser);
	if (parser.pos != text.length) {
		ast.errorMessage = "L-Lower: unexpected trailing tokens in pass schedule";
		ast.errorOffset = parser.pos;
		return false;
	}
	ast.root = root;
	return true;
}

private struct ScheduleParser {
	const(char)[] text;
	ScheduleAst* ast;
	size_t pos = 0;
}

private void skipSpace(ref ScheduleParser parser) {
	while (parser.pos < parser.text.length && (parser.text[parser.pos] == ' ' || parser.text[parser.pos] == '\t' || parser.text[parser.pos] == '\n' || parser.text[parser.pos] == '\r'))
		++parser.pos;
}

private const(char)[] readIdent(ref ScheduleParser parser) {
	skipSpace(parser);
	immutable start = parser.pos;
	if (parser.pos < parser.text.length && isIdentStart(parser.text[parser.pos])) {
		++parser.pos;
		while (parser.pos < parser.text.length && isIdentCont(parser.text[parser.pos])) ++parser.pos;
	}
	return parser.text[start .. parser.pos];
}

private size_t addNode(ref ScheduleParser parser, NodeKind kind, const(char)[] name, const(size_t)[] childIds) {
	immutable firstChild = fp.dynarray.size(parser.ast.children);
	foreach (child; childIds)
		if (!fp.dynarray.pushBack(parser.ast.children, child)) return fp.pointer.notFound;
	immutable index = fp.dynarray.size(parser.ast.nodes);
	if (!fp.dynarray.pushBack(parser.ast.nodes, ScheduleNode(kind, name, firstChild, childIds.length))) return fp.pointer.notFound;
	return index;
}

// bounded: `maxScheduleDepth`, checked on entry
private size_t parseExpr(ref ScheduleParser parser, size_t depth) {
	if (depth >= maxScheduleDepth) {
		parser.ast.errorMessage = "L-Lower: pass schedule nests deeper than the parser allows";
		parser.ast.errorOffset = parser.pos;
		return fp.pointer.notFound;
	}
	const name = readIdent(parser);
	if (name.length == 0) {
		parser.ast.errorMessage = "L-Lower: expected a pass or combinator name in schedule";
		parser.ast.errorOffset = parser.pos;
		return fp.pointer.notFound;
	}
	skipSpace(parser);
	if (parser.pos < parser.text.length && parser.text[parser.pos] == '(')
		return parseCombinator(parser, name, depth);
	if (combinatorKind(name) != NodeKind.pass) {
		parser.ast.errorMessage = "L-Lower: schedule combinator requires a parenthesized argument list";
		parser.ast.errorOffset = parser.pos;
		return fp.pointer.notFound;
	}
	return addNode(parser, NodeKind.pass, name, null);
}

// bounded: `maxScheduleDepth`, through `parseExpr`
private size_t parseCombinator(ref ScheduleParser parser, const(char)[] name, size_t depth) {
	immutable kind = combinatorKind(name);
	if (kind == NodeKind.pass) {
		parser.ast.errorMessage = "L-Lower: unknown schedule combinator";
		parser.ast.errorOffset = parser.pos;
		return fp.pointer.notFound;
	}
	++parser.pos; // consume '('
	fp.dynarray.DynamicArray!size_t childIds;
	scope(exit) fp.dynarray.free(childIds);
	skipSpace(parser);
	if (parser.pos < parser.text.length && parser.text[parser.pos] == ')') {
		++parser.pos;
		if (kind != NodeKind.sequential && kind != NodeKind.parallel) {
			parser.ast.errorMessage = "L-Lower: this schedule combinator requires exactly one child expression";
			parser.ast.errorOffset = parser.pos;
			return fp.pointer.notFound;
		}
		return addNode(parser, kind, null, null);
	}
	for (;;) {
		immutable child = parseExpr(parser, depth + 1);
		if (child == fp.pointer.notFound) return fp.pointer.notFound;
		if (!fp.dynarray.pushBack(childIds, child)) return fp.pointer.notFound;
		skipSpace(parser);
		if (parser.pos < parser.text.length && parser.text[parser.pos] == ',') {
			++parser.pos;
			continue;
		}
		if (parser.pos < parser.text.length && parser.text[parser.pos] == ')') {
			++parser.pos;
			break;
		}
		parser.ast.errorMessage = "L-Lower: expected `,` or `)` in schedule combinator";
		parser.ast.errorOffset = parser.pos;
		return fp.pointer.notFound;
	}
	immutable unary = kind == NodeKind.depthFirst || kind == NodeKind.breadthFirst || kind == NodeKind.untilStable;
	if (unary && fp.dynarray.size(childIds) != 1) {
		parser.ast.errorMessage = "L-Lower: this schedule combinator takes exactly one child expression";
		parser.ast.errorOffset = parser.pos;
		return fp.pointer.notFound;
	}
	return addNode(parser, kind, null, fp.dynarray.slice(childIds));
}

private bool isIdentStart(char character) {
	return (character >= 'a' && character <= 'z') || (character >= 'A' && character <= 'Z') || character == '_';
}

private bool isIdentCont(char character) {
	return isIdentStart(character) || (character >= '0' && character <= '9') || character == '.';
}

private NodeKind combinatorKind(const(char)[] name) {
	if (name == "sequential") return NodeKind.sequential;
	if (name == "parallel") return NodeKind.parallel;
	if (name == "depth_first" || name == "depthFirst") return NodeKind.depthFirst;
	if (name == "breadth_first" || name == "breadthFirst") return NodeKind.breadthFirst;
	if (name == "until_stable" || name == "untilStable") return NodeKind.untilStable;
	return NodeKind.pass;
}


// --- unified registry --------------------------------------------------------

/// Looks up a registered pass or check by `name` in `registry`, or null if unregistered.
///
/// Params:
///   registry = Pass registry to search.
///   name = Pass or check name.
///
/// Returns: Pointer to the matching `PassEntry`, or null.
/// Examples:
/// ---
/// PassRegistry registry;
/// scope(exit) free(registry);
/// assert(find(registry, "missing") is null);
/// ---
const(PassEntry)* find(ref const PassRegistry registry, const(char)[] name) {
	foreach (ref entry; fp.dynarray.slice(registry.entries))
		if (fp.string.slice(entry.name) == name) return &entry;
	return null;
}

/// Registers a compiler-provided lowering or emission pass `handler` under `name` in `registry`.
/// Returns false on allocation refusal.
///
/// Params:
///   registry = Pass registry.
///   name = Canonical pass name (e.g. `"inline_functions"`).
///   handler = Pass handler callback.
///
/// Returns: True on success, false on allocation refusal.
/// Examples:
/// ---
/// static PassOutcome noop(ref PassContext, ref bool) @nogc nothrow { return PassOutcome.done; }
/// PassRegistry registry;
/// scope(exit) free(registry);
/// assert(registerCompilerPass(registry, "noop", &noop));
/// assert(find(registry, "noop") !is null);
/// ---
bool registerCompilerPass(ref PassRegistry registry, const(char)[] name, CompilerPassFn handler) {
	foreach (ref existing; fp.dynarray.slice(registry.entries)) {
		if (fp.string.slice(existing.name) == name) {
			existing.kind = PassKind.compilerPass;
			existing.passHandler = handler;
			existing.checkHandler = null;
			return true;
		}
	}
	auto owned = fp.string.clone(name);
	if (owned.isNull && name.length > 0) return false;
	auto entry = PassEntry([ecrs.registry.invalidEntity, ecrs.registry.invalidEntity], owned.isNull ? fp.string.String.init : owned.get, PassKind.compilerPass, 0, handler, null);
	if (fp.dynarray.pushBack(registry.entries, entry)) return true;
	fp.string.free(entry.name);
	return false;
}

/// Registers a compiler-provided per-entity semantic check `handler` under `name` in `registry`.
/// Returns false on allocation refusal.
///
/// Params:
///   registry = Pass registry.
///   name = Canonical or legacy check name (e.g. `"functionArity"`).
///   handler = Check callback.
///
/// Returns: True on success, false on allocation refusal.
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import doir.query;
/// static import ecrs.registry;
/// static bool okCheck(ref doir.query.QueryEngine, ref doir.core.evaluation.Evaluation, ecrs.registry.EntityId, ecrs.registry.EntityId) @nogc nothrow { return true; }
/// PassRegistry registry;
/// scope(exit) free(registry);
/// assert(registerCompilerCheck(registry, "okCheck", &okCheck));
/// assert(find(registry, "okCheck") !is null);
/// ---
bool registerCompilerCheck(ref PassRegistry registry, const(char)[] name, CompilerCheckFn handler) {
	foreach (ref existing; fp.dynarray.slice(registry.entries)) {
		if (fp.string.slice(existing.name) == name) {
			existing.kind = PassKind.compilerCheck;
			existing.checkHandler = handler;
			existing.passHandler = null;
			return true;
		}
	}
	auto owned = fp.string.clone(name);
	if (owned.isNull && name.length > 0) return false;
	auto entry = PassEntry([ecrs.registry.invalidEntity, ecrs.registry.invalidEntity], owned.isNull ? fp.string.String.init : owned.get, PassKind.compilerCheck, 0, null, handler);
	if (fp.dynarray.pushBack(registry.entries, entry)) return true;
	fp.string.free(entry.name);
	return false;
}

/// Registers every compiler-provided built-in semantic check (`functionArity`, `function_arity`, `nameReuse`) in `registry`.
/// Returns false on allocation refusal.
///
/// Params:
///   registry = Pass registry to populate.
///
/// Returns: True on success, false on allocation refusal.
/// Examples:
/// ---
/// PassRegistry registry;
/// scope(exit) free(registry);
/// assert(registerBuiltinChecks(registry));
/// assert(find(registry, "functionArity") !is null);
/// assert(find(registry, "function_arity") !is null);
/// ---
bool registerBuiltinChecks(ref PassRegistry registry) {
	if (!registerCompilerCheck(registry, "functionArity", &builtinFunctionArityCheck)) return false;
	if (!registerCompilerCheck(registry, "function_arity", &builtinFunctionArityCheck)) return false;
	return registerCompilerCheck(registry, "nameReuse", &builtinNoopCheck);
}

/// Registers every `compiler.levels.bind_pass` function recorded in `tower.bound` into `registry`.
/// Returns false on allocation refusal.
///
/// Params:
///   registry = Pass registry to populate.
///   tower = Finished tower carrying `bound` pass declarations.
///   strings = String table naming each bound pass.
///
/// Returns: True on success, false on allocation refusal.
/// Examples:
/// ---
/// static import doir.core.strings;
/// static import doir.tower;
/// PassRegistry registry;
/// scope(exit) free(registry);
/// doir.tower.Tower tower;
/// doir.core.strings.Strings strings;
/// assert(registerBoundPasses(registry, tower, strings));
/// ---
bool registerBoundPasses(ref PassRegistry registry, ref const doir.tower.Tower tower, ref const doir.core.strings.Strings strings) {
	foreach (ref item; fp.dynarray.slice(tower.bound)) {
		const text = doir.core.strings.text(strings, item.name);
		const existing = find(registry, text);
		if (existing !is null && (existing.kind != PassKind.compilerPass || (text != "assign_registers" && text != "lower_abi"))) continue;
		auto owned = fp.string.clone(text);
		if (owned.isNull && text.length > 0) return false;
		auto entry = PassEntry([item.subject, item.site], owned.isNull ? fp.string.String.init : owned.get, PassKind.boundFunction, item.level, null, null, item.imported);
		if (!fp.dynarray.pushBack(registry.entries, entry)) {
			fp.string.free(entry.name);
			return false;
		}
	}
	return true;
}


// --- L-Bind validation and visibility ----------------------------------------

/// Validates that bound function `fnEntity` has signature `(entity: compiler.entity) -> void | <integer>` (`L-Bind`).
/// Reports an error at `site` and returns false if invalid.
///
/// Params:
///   evaluation = Active core evaluation.
///   site = `bind_pass`, `check`, or `lower_to` site for diagnostics.
///   fnEntity = Bound DOIR function entity.
///
/// Returns: True if `fnEntity` satisfies the `L-Bind` signature contract.
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable entity = ecrs.context.addEntity(store);
/// assert(!validateBoundSignature(evaluation, entity, entity));
/// ---
bool validateBoundSignature(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId fnEntity) {
	auto store = evaluation.store;
	if (fnEntity == ecrs.registry.invalidEntity || !doir.core.evaluation.hasBody(*store, fnEntity)) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "L-Bind: bound pass must be a function with a body", "declare a function `(entity: std.meta.entity) -> void` or returning an integer");
		return false;
	}
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, fnEntity);
	if (declared is null) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "L-Bind: bound pass function has no resolved function type", "declare the function with signature `(entity: std.meta.entity) -> void` or returning an integer");
		return false;
	}
	immutable fnType = doir.core.types.demandThrough(evaluation, declared.type);
	if (doir.core.types.shapeOf(*store, fnType) != doir.core.types.Shape.function_) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "L-Bind: bound pass target is not a function", "pass a function declaration to `compiler.levels.bind_pass`");
		return false;
	}
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, fnType);
	const formal = inputs is null ? null : fp.dynarray.slice(inputs.related);
	if (formal.length != 1) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "L-Bind: bound pass function must take exactly one parameter `(entity: compiler.entity)`", "change the signature to `(e: std.meta.entity) -> void` or `(e: std.meta.entity) -> std.u8`");
		return false;
	}
	const paramTypeComp = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, formal[0]);
	immutable paramType = paramTypeComp is null ? ecrs.registry.invalidEntity : doir.core.types.demandThrough(evaluation, paramTypeComp.type);
	if (!isCompilerEntityType(evaluation, paramType)) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "L-Bind: bound pass parameter must have type `compiler.entity` (`std.meta.entity`)", "type the parameter as `std.meta.entity` or `compiler.entity`");
		return false;
	}
	const returned = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*store, fnType);
	if (returned is null) return true;
	immutable retType = doir.core.types.demandThrough(evaluation, returned.type);
	if (retType == ecrs.registry.invalidEntity || retType == doir.core.resolution.builtinNamed(evaluation, "void")) return true;
	if (doir.core.types.shapeOf(*store, retType) == doir.core.types.Shape.base) {
		const def = ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(*store, retType);
		immutable flags = doir.core.types.flagsAt(evaluation, retType, doir.core.positions.end);
		if (def !is null && def.size > 0 && def.size <= 64 && (flags & doir.core.components.ast.Flags.Float) == 0) return true;
	}
	cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "L-Bind: bound pass return type must be `void` or an integer type", "return `void`, `std.u1`, `std.u8`, or another integer type");
	return false;
}

/// Checks whether a pass entry `entry` is visible to run on lowering edge `fromLevel -> toLevel` (`L-Bind`: `LevelOf(f) ∈ {fromLevel, toLevel} ∪ Below(fromLevel) ∪ Below(toLevel)`).
///
/// Params:
///   tower = Finished tower.
///   entry = Registered pass entry.
///   fromLevel = Source level index `F` of edge `F -> T`.
///   toLevel = Destination level index `T` of edge `F -> T`.
///
/// Returns: True if `entry` is permitted to run on edge `F -> T`.
/// Examples:
/// ---
/// static import doir.tower;
/// doir.tower.Tower tower;
/// PassEntry entry;
/// entry.kind = PassKind.compilerPass;
/// assert(visibleForEdge(tower, entry, 0, 0));
/// ---
bool visibleForEdge(ref const doir.tower.Tower tower, ref const PassEntry entry, size_t fromLevel, size_t toLevel) {
	if (entry.kind != PassKind.boundFunction || entry.imported) return true;
	immutable count = fp.dynarray.size(tower.levels);
	if (toLevel >= count || fromLevel >= count) return false;
	if (entry.level == toLevel || entry.level == fromLevel) return true;
	return entry.level < 64 && (((tower.levels[toLevel].below | tower.levels[fromLevel].below) & (1UL << entry.level)) != 0);
}

/// Checks whether a check entry `entry` is visible to analyse level `checkedLevel` (`L-Bind`: `LevelOf(f) ∈ Below(checkedLevel)`).
///
/// Params:
///   tower = Finished tower.
///   entry = Registered check entry.
///   checkedLevel = Level index `T` being checked during ascent.
///
/// Returns: True if `entry` is permitted to check level `T`.
/// Examples:
/// ---
/// static import doir.tower;
/// doir.tower.Tower tower;
/// PassEntry entry;
/// entry.kind = PassKind.compilerCheck;
/// assert(visibleForCheck(tower, entry, 0));
/// ---
bool visibleForCheck(ref const doir.tower.Tower tower, ref const PassEntry entry, size_t checkedLevel) {
	if (entry.kind != PassKind.boundFunction) return true;
	if (checkedLevel >= fp.dynarray.size(tower.levels)) return false;
	return entry.level < 64 && (tower.levels[checkedLevel].below & (1UL << entry.level)) != 0;
}


// --- check and schedule execution --------------------------------------------

/// Executes one registered `L-Sema` check `entry` on a single declaration `entity`.
/// Reports diagnostics through `evaluation` and returns false if the check failed or reported an error.
///
/// Params:
///   engine = Build query engine.
///   evaluation = Active core evaluation.
///   comptime = Build comptime host for running user `bind_pass` check functions.
///   entry = Registered check entry (built-in or `boundFunction`).
///   checkSite = `compiler.levels.check` call site entity.
///   entity = Declaration entity to check.
///
/// Returns: True if `entity` passed the check without errors, false otherwise.
/// Examples:
/// ---
/// static import doir.comptime;
/// static import doir.core.evaluation;
/// static import doir.query;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// doir.comptime.Host comptime;
/// scope(exit) doir.comptime.free(comptime);
/// PassRegistry registry;
/// scope(exit) free(registry);
/// assert(registerBuiltinChecks(registry));
/// immutable entity = ecrs.context.addEntity(store);
/// assert(runCheckEntity(engine, evaluation, comptime, *find(registry, "nameReuse"), entity, entity));
/// ---
bool runCheckEntity(ref doir.query.QueryEngine engine, ref doir.core.evaluation.Evaluation evaluation, ref doir.comptime.Host comptime, ref const PassEntry entry, ecrs.registry.EntityId checkSite, ecrs.registry.EntityId entity) {
	if (entry.kind == PassKind.compilerCheck)
		return entry.checkHandler is null || entry.checkHandler(engine, evaluation, checkSite, entity);
	if (entry.kind != PassKind.boundFunction) return true;
	if (!validateBoundSignature(evaluation, entry.site != ecrs.registry.invalidEntity ? entry.site : checkSite, entry.functionEntity))
		return false;
	immutable beforeErrors = countErrors(evaluation);
	immutable savedRewrite = evaluation.rewriteRoot;
	immutable savedReadOnly = evaluation.readOnlyIr;
	evaluation.rewriteRoot = ecrs.registry.invalidEntity;
	evaluation.readOnlyIr = true;
	scope(exit) {
		evaluation.rewriteRoot = savedRewrite;
		evaluation.readOnlyIr = savedReadOnly;
	}
	doir.core.components.semantics.Comptime[1] passed = [doir.core.components.semantics.Comptime([entity], 0, doir.core.components.semantics.ComptimeKind.entity)];
	doir.core.components.semantics.Comptime ignored;
	immutable outcome = doir.comptime.evaluate(comptime, evaluation, checkSite, entry.functionEntity, passed[], ignored, doir.comptime.FailurePolicy.reportErrors);
	if (outcome == doir.core.host.HookResult.failed) return false;
	if (outcome == doir.core.host.HookResult.pending) {
		cast(void) doir.core.evaluation.report(evaluation, checkSite, diagnose.Kind.error, "L-Sema: bound check function could not be executed on the comptime host", "ensure the check uses only comptime-supported operations and `std.meta.*` hooks");
		return false;
	}
	return countErrors(evaluation) == beforeErrors;
}

/// Parses and executes `scheduleText` against `registry` and `context`, updating `changed` if any pass modified the store or returned nonzero (`L-Lower`).
///
/// Params:
///   registry = Unified pass and check registry.
///   context = Active lowering edge execution context.
///   scheduleText = Declared schedule string from `lower_to` (empty = pass-through).
///   changed = Set to true if any pass in the schedule mutated the store or signaled change.
///
/// Returns: Overall `PassOutcome` (`done`, `pending`, or `failed`).
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// PassRegistry registry;
/// scope(exit) free(registry);
/// PassContext context;
/// context.evaluation = &evaluation;
/// bool changed = false;
/// assert(runSchedule(registry, context, "", changed) == PassOutcome.done);
/// assert(!changed);
/// ---
PassOutcome runSchedule(ref const PassRegistry registry, ref PassContext context, const(char)[] scheduleText, ref bool changed) {
	assert(context.evaluation !is null, "runSchedule requires a non-null evaluation");
	ScheduleAst ast;
	scope(exit) free(ast);
	if (!parseSchedule(scheduleText, ast)) {
		const message = ast.errorMessage.length != 0 ? ast.errorMessage : "L-Lower: malformed pass schedule";
		cast(void) doir.core.evaluation.report(*context.evaluation, context.edgeSite, diagnose.Kind.error, message, "write a valid schedule such as `sequential(inline_functions, assign_registers, lower_functions)` or `\"\"`");
		return PassOutcome.failed;
	}
	return executeNode(registry, context, ast, ast.root, WalkMode.whole, ecrs.registry.invalidEntity, changed);
}

/// Runs any per-block `BlockPasses` schedules (`OPT-Block`, core attribute ID 18) attached to blocks inside `root`, scoping each schedule strictly to its annotated block.
///
/// Params:
///   registry = Unified pass registry.
///   context = Active lowering context.
///   root = Root block to scan for annotated blocks.
///   changed = Set to true if any block pass mutated the store or returned non-zero.
///
/// Returns: Execution outcome (`done`, `pending`, or `failed`).
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// PassRegistry registry;
/// scope(exit) free(registry);
/// PassContext context;
/// context.evaluation = &evaluation;
/// bool changed;
/// changed = false;
/// assert(runBlockPasses(registry, context, ecrs.context.addEntity(store), changed) == PassOutcome.done);
/// ---
PassOutcome runBlockPasses(ref const PassRegistry registry, ref PassContext context, ecrs.registry.EntityId root, ref bool changed) {
	assert(context.evaluation !is null, "runBlockPasses requires a non-null evaluation");
	if (root == ecrs.registry.invalidEntity || context.evaluation.strings is null) return PassOutcome.done;
	auto store = context.evaluation.store;
	immutable compId = ecrs.registry.componentId!(doir.core.components.types.BlockPasses)();
	if (compId == fp.pointer.notFound || ecrs.context.getStorage(*store, compId) is null)
		return PassOutcome.done;
	return walkBlockPasses(registry, context, root, 0, changed);
}

private size_t levelContainingEntity(ref const doir.tower.Tower tower, ref const ecrs.context.Context store, ecrs.registry.EntityId entity) {
	ecrs.registry.EntityId current = entity;
	foreach (step; 0 .. doir.core.locations.maxClimb) {
		immutable level = doir.tower.levelOfRoot(tower, current);
		if (level != fp.pointer.notFound) return level;
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(store, current);
		if (parent is null) break;
		current = parent.parent;
	}
	return fp.pointer.notFound;
}

/// Executes the `BlockPasses` schedule attached directly to `block` (if any), scoping IR mutations strictly inside `block` (`OPT-Block`, `M-Freeze`).
///
/// Params:
///   registry = Unified pass registry.
///   context = Active pass execution context.
///   block = Annotated block entity to optimize.
///   changed = Set to true if any block pass mutated the store.
///
/// Returns: Overall pass outcome (`done`, `pending`, or `failed`).
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// PassRegistry registry;
/// scope(exit) free(registry);
/// PassContext context;
/// context.evaluation = &evaluation;
/// bool changed;
/// changed = false;
/// assert(runSingleBlockPass(registry, context, ecrs.context.addEntity(store), changed) == PassOutcome.done);
/// ---
PassOutcome runSingleBlockPass(ref const PassRegistry registry, ref PassContext context, ecrs.registry.EntityId block, ref bool changed) {
	assert(context.evaluation !is null, "runSingleBlockPass requires a non-null evaluation");
	if (block == ecrs.registry.invalidEntity || context.evaluation.strings is null) return PassOutcome.done;
	auto store = context.evaluation.store;
	if ((doir.core.types.flagsAt(*context.evaluation, block, doir.core.positions.end) & doir.core.components.ast.Flags.Namespace) != 0)
		return PassOutcome.done;
	const attached = resolveBlockPassesForEntity(*store, block);
	if (attached.isNull) return PassOutcome.done;
	const scheduleText = doir.core.strings.text(*context.evaluation.strings, attached.get.passNames);
	if (scheduleText.length == 0) return PassOutcome.done;
	immutable savedRoot = context.activeRoot;
	immutable savedSite = context.edgeSite;
	immutable savedFrom = context.fromLevel;
	immutable savedHasRuntime = context.hasRuntimeCode;
	context.activeRoot = block;
	context.edgeSite = block;
	if (context.tower !is null) {
		immutable blockLevel = levelContainingEntity(*context.tower, *store, block);
		if (blockLevel != fp.pointer.notFound) context.fromLevel = blockLevel;
	}
	context.hasRuntimeCode = true;
	scope(exit) {
		context.activeRoot = savedRoot;
		context.edgeSite = savedSite;
		context.fromLevel = savedFrom;
		context.hasRuntimeCode = savedHasRuntime;
	}
	return runSchedule(registry, context, scheduleText, changed);
}

private auto resolveBlockPassesForEntity(ref const ecrs.context.Context store, ecrs.registry.EntityId block) {
	if (const direct = ecrs.context.findComponent!(doir.core.components.types.BlockPasses)(store, block))
		return doir.core.attributes.effectiveBlockPassesOf(store, block);
	// Inherit an enclosing namespace's `BlockPasses` onto function bodies, not onto every inner sub-block inside a function.
	if (const typed = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(store, block)) {
		if (doir.core.types.shapeOf(store, doir.core.types.through(store, typed.type)) == doir.core.types.Shape.function_)
			return doir.core.attributes.effectiveBlockPassesOf(store, block);
	}
	return typeof(doir.core.attributes.effectiveBlockPassesOf(store, block)).init;
}

// bounded: `doir.core.limits.maxNesting`, the maximum block nesting depth
private PassOutcome walkBlockPasses(ref const PassRegistry registry, ref PassContext context, ecrs.registry.EntityId block, size_t depth, ref bool changed) {
	if (depth >= doir.core.limits.maxNesting) return PassOutcome.done;
	immutable singleOutcome = runSingleBlockPass(registry, context, block, changed);
	if (singleOutcome != PassOutcome.done) return singleOutcome;
	auto store = context.evaluation.store;
	const entries = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, block);
	if (entries is null) return PassOutcome.done;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) snapshot;
	scope(exit) fp.dynarray.free(snapshot);
	foreach (child; fp.dynarray.slice(entries.related)) {
		if (isNestedLevelRoot(context, child)) continue;
		if (!fp.dynarray.pushBack(snapshot, child)) {
			context.evaluation.refused = true;
			return PassOutcome.failed;
		}
	}
	foreach (child; fp.dynarray.slice(snapshot)) {
		if (!ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, child)) continue;
		immutable nested = walkBlockPasses(registry, context, child, depth + 1, changed);
		if (nested != PassOutcome.done) return nested;
	}
	return PassOutcome.done;
}


// --- internal execution helpers ----------------------------------------------

private enum WalkMode : ubyte {
	whole,
	singleEntity,
}

// bounded: `maxScheduleDepth`, enforced by `parseSchedule`
private PassOutcome executeNode(ref const PassRegistry registry, ref PassContext context, ref const ScheduleAst ast, size_t nodeIdx, WalkMode mode, ecrs.registry.EntityId targetEntity, ref bool changed) {
	const node = &ast.nodes[nodeIdx];
	const children = fp.dynarray.slice(ast.children)[node.firstChild .. node.firstChild + node.childCount];
	final switch (node.kind) {
		case NodeKind.empty:
			return PassOutcome.done;
		case NodeKind.sequential, NodeKind.parallel:
			foreach (childIdx; children) {
				immutable outcome = executeNode(registry, context, ast, childIdx, mode, targetEntity, changed);
				if (outcome != PassOutcome.done) return outcome;
			}
			return PassOutcome.done;
		case NodeKind.depthFirst:
			return executeWalk(registry, context, ast, children[0], false, changed);
		case NodeKind.breadthFirst:
			return executeWalk(registry, context, ast, children[0], true, changed);
		case NodeKind.untilStable:
			return executeUntilStable(registry, context, ast, children[0], mode, targetEntity, changed);
		case NodeKind.pass:
			return executePass(registry, context, node.name, mode, targetEntity, changed);
	}
}

private PassOutcome executeUntilStable(ref const PassRegistry registry, ref PassContext context, ref const ScheduleAst ast, size_t childIndex, WalkMode mode, ecrs.registry.EntityId targetEntity, ref bool changed) {
	foreach (iteration; 0 .. maxFixedPointIterations) {
		bool iterChanged;
		iterChanged = false;
		immutable outcome = executeNode(registry, context, ast, childIndex, mode, targetEntity, iterChanged);
		if (outcome != PassOutcome.done) return outcome;
		if (!iterChanged) return PassOutcome.done;
		changed = true;
	}
	cast(void) doir.core.evaluation.report(*context.evaluation, context.edgeSite, diagnose.Kind.error, "L-Lower: `until_stable` pass schedule did not converge within 64 iterations", "ensure every rewrite rule makes progress toward a fixed point");
	return PassOutcome.failed;
}

private PassOutcome executeWalk(ref const PassRegistry registry, ref PassContext context, ref const ScheduleAst ast, size_t childIdx, bool breadthFirst, ref bool changed) {
	const childNode = &ast.nodes[childIdx];
	if (childNode.kind == NodeKind.pass) {
		const entry = findPassForEdge(registry, childNode.name, context);
		if (entry !is null && entry.kind == PassKind.compilerPass)
			return executePass(registry, context, childNode.name, WalkMode.whole, ecrs.registry.invalidEntity, changed);
	}
	if (context.loweredRoots.length > 0) {
		immutable savedActive = context.activeRoot;
		scope(exit) context.activeRoot = savedActive;
		foreach (loweredRoot; context.loweredRoots) {
			context.activeRoot = loweredRoot;
			immutable outcome = breadthFirst
				? walkBreadthFirst(registry, context, ast, childIdx, loweredRoot, changed)
				: walkDepthFirst(registry, context, ast, childIdx, loweredRoot, 0, changed);
			if (outcome != PassOutcome.done) return outcome;
		}
		return PassOutcome.done;
	}
	immutable root = context.activeRoot != ecrs.registry.invalidEntity ? context.activeRoot : context.program;
	if (root == ecrs.registry.invalidEntity) return PassOutcome.done;
	if (breadthFirst) return walkBreadthFirst(registry, context, ast, childIdx, root, changed);
	return walkDepthFirst(registry, context, ast, childIdx, root, 0, changed);
}

// bounded: `doir.core.limits.maxNesting`, the maximum block nesting depth
private PassOutcome walkDepthFirst(ref const PassRegistry registry, ref PassContext context, ref const ScheduleAst ast, size_t childIdx, ecrs.registry.EntityId block, size_t depth, ref bool changed) {
	if (depth > doir.core.limits.maxNesting) return PassOutcome.done;
	auto store = context.evaluation.store;
	if (!doir.core.evaluation.ensureBodyHydrated(*context.evaluation, block)) return PassOutcome.failed;
	const entries = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, block);
	if (entries is null) return PassOutcome.done;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) snapshot;
	scope(exit) fp.dynarray.free(snapshot);
	foreach (item; fp.dynarray.slice(entries.related)) {
		if (!fp.dynarray.pushBack(snapshot, item)) {
			context.evaluation.refused = true;
			return PassOutcome.failed;
		}
	}
	foreach (entity; fp.dynarray.slice(snapshot)) {
		if (isNestedLevelRoot(context, entity)) continue;
		if (doir.core.evaluation.hasBody(*store, entity)) {
			immutable nested = walkDepthFirst(registry, context, ast, childIdx, entity, depth + 1, changed);
			if (nested != PassOutcome.done) return nested;
		}
		immutable outcome = executeNode(registry, context, ast, childIdx, WalkMode.singleEntity, entity, changed);
		if (outcome != PassOutcome.done) return outcome;
	}
	return PassOutcome.done;
}

private PassOutcome walkBreadthFirst(ref const PassRegistry registry, ref PassContext context, ref const ScheduleAst ast, size_t childIdx, ecrs.registry.EntityId root, ref bool changed) {
	auto store = context.evaluation.store;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) queue;
	scope(exit) fp.dynarray.free(queue);
	if (!enqueueChildren(*context.evaluation, context, root, queue)) return PassOutcome.failed;
	size_t head = 0;
	while (head < fp.dynarray.size(queue)) {
		immutable entity = queue[head++];
		immutable outcome = executeNode(registry, context, ast, childIdx, WalkMode.singleEntity, entity, changed);
		if (outcome != PassOutcome.done) return outcome;
		if (doir.core.evaluation.hasBody(*store, entity))
			if (!enqueueChildren(*context.evaluation, context, entity, queue)) return PassOutcome.failed;
	}
	return PassOutcome.done;
}

private bool enqueueChildren(ref doir.core.evaluation.Evaluation evaluation, ref const PassContext context, ecrs.registry.EntityId block, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) queue) {
	if (!doir.core.evaluation.ensureBodyHydrated(evaluation, block)) return false;
	const entries = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, block);
	if (entries is null) return true;
	foreach (item; fp.dynarray.slice(entries.related)) {
		if (isNestedLevelRoot(context, item)) continue;
		if (!fp.dynarray.pushBack(queue, item)) {
			evaluation.refused = true;
			return false;
		}
	}
	return true;
}

private bool isNestedLevelRoot(ref const PassContext context, ecrs.registry.EntityId entity) {
	if (context.tower is null || entity == context.activeRoot) return false;
	return doir.tower.levelOfRoot(*context.tower, entity) != fp.pointer.notFound;
}

private const(PassEntry)* findPassForEdge(ref const PassRegistry registry, const(char)[] name, ref const PassContext context) {
	const(PassEntry)* compilerFallback = null;
	const(PassEntry)* invisibleBound = null;
	foreach (ref entry; fp.dynarray.slice(registry.entries)) {
		if (fp.string.slice(entry.name) != name) continue;
		if (entry.kind == PassKind.boundFunction) {
			if (context.tower is null || visibleForEdge(*context.tower, entry, context.fromLevel, context.toLevel))
				return &entry;
			if (invisibleBound is null) invisibleBound = &entry;
		} else if (compilerFallback is null) {
			compilerFallback = &entry;
		}
	}
	return compilerFallback !is null ? compilerFallback : invisibleBound;
}

private PassOutcome executePass(ref const PassRegistry registry, ref PassContext context, const(char)[] name, WalkMode mode, ecrs.registry.EntityId targetEntity, ref bool changed) {
	version(DoirPhaseProfile) {
		static import bc.thread;
		static import fp.io;
		immutable tp0 = bc.thread.monotonicNanoseconds();
		scope(exit) {
			immutable tpMs = (bc.thread.monotonicNanoseconds() - tp0) / 1_000_000;
			if (tpMs >= 1) cast(void) fp.io.print(fp.io.Console.error, "[PROF] pass ", name, ": ", tpMs, "ms\n");
		}
	}
	const entry = findPassForEdge(registry, name, context);
	if (entry is null) {
		auto message = fp.string.joined("L-Lower: unknown pass `", name, "` in lowering schedule");
		if (message.isNull) {
			context.evaluation.refused = true;
			return PassOutcome.failed;
		}
		scope(exit) fp.string.free(message.get);
		cast(void) doir.core.evaluation.report(*context.evaluation, context.edgeSite, diagnose.Kind.error, fp.string.slice(message.get), "name a compiler-provided pass or bind a function with `compiler.levels.bind_pass`");
		return PassOutcome.failed;
	}
	final switch (entry.kind) {
		case PassKind.compilerPass:
			return entry.passHandler is null ? PassOutcome.done : entry.passHandler(context, changed);
		case PassKind.compilerCheck:
			return PassOutcome.done;
		case PassKind.boundFunction:
			if (context.tower !is null && !visibleForEdge(*context.tower, *entry, context.fromLevel, context.toLevel)) {
				immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([entry.site], "bound here, outside the lowering edge's levels and those beneath them")];
				cast(void) doir.core.evaluation.report(*context.evaluation, context.edgeSite, diagnose.Kind.error, "L-Bind: pass function is not declared in the lowering edge's levels or beneath them", "define and bind this lowering pass in the source or destination level or beneath them", related[]);
				return PassOutcome.failed;
			}
			if (!context.hasRuntimeCode) return PassOutcome.done;
			if (mode == WalkMode.whole && context.loweredRoots.length > 0) {
				foreach (loweredRoot; context.loweredRoots) {
					immutable outcome = runBoundPassEntity(context, *entry, loweredRoot, changed, loweredRoot);
					if (outcome != PassOutcome.done) return outcome;
				}
				return PassOutcome.done;
			}
			immutable activeScope = context.activeRoot != ecrs.registry.invalidEntity ? context.activeRoot : context.program;
			immutable entity = mode == WalkMode.singleEntity ? targetEntity : activeScope;
			return runBoundPassEntity(context, *entry, entity, changed, activeScope);
	}
}

private PassOutcome runBoundPassEntity(ref PassContext context, ref const PassEntry entry, ecrs.registry.EntityId entity, ref bool changed, ecrs.registry.EntityId rewriteScope) {
	auto evaluation = context.evaluation;
	if (context.comptime is null) {
		doir.core.evaluation.pending(*evaluation, context.edgeSite, "bound pass execution requires a comptime host");
		return PassOutcome.pending;
	}
	if (!validateBoundSignature(*evaluation, entry.site != ecrs.registry.invalidEntity ? entry.site : context.edgeSite, entry.functionEntity))
		return PassOutcome.failed;
	immutable beforeMutations = evaluation.storeMutations;
	immutable beforeErrors = countErrors(*evaluation);
	immutable savedRewrite = evaluation.rewriteRoot;
	immutable savedTarget = evaluation.activeTarget;
	evaluation.rewriteRoot = rewriteScope != ecrs.registry.invalidEntity ? rewriteScope : context.program;
	evaluation.activeTarget = cast(uint) context.targetIndex;
	scope(exit) {
		evaluation.rewriteRoot = savedRewrite;
		evaluation.activeTarget = savedTarget;
	}

	doir.core.components.semantics.Comptime[1] passed = [doir.core.components.semantics.Comptime([entity], 0, doir.core.components.semantics.ComptimeKind.entity)];
	doir.core.components.semantics.Comptime result;
	immutable outcome = doir.comptime.evaluate(*context.comptime, *evaluation, context.edgeSite, entry.functionEntity, passed[], result, doir.comptime.FailurePolicy.reportErrors);
	if (outcome == doir.core.host.HookResult.failed || countErrors(*evaluation) > beforeErrors)
		return PassOutcome.failed;
	if (outcome == doir.core.host.HookResult.pending) return PassOutcome.pending;
	if (evaluation.storeMutations > beforeMutations || (result.kind == doir.core.components.semantics.ComptimeKind.integer && result.bits != 0))
		changed = true;
	if (evaluation.verifyPasses && evaluation.storeMutations > beforeMutations && !verifyAfterPass(context, fp.string.slice(entry.name), entity))
		return PassOutcome.failed;
	return PassOutcome.done;
}

private struct RetiredQueryState {
	const(ecrs.context.Context)* store = null;
	ecrs.registry.EntityId target = ecrs.registry.invalidEntity;
}

private bool isRetiredForTarget(const(void)* rawContext, ecrs.registry.EntityId entity) @trusted {
	const state = cast(const(RetiredQueryState)*) rawContext;
	if (state is null || state.store is null || state.target == ecrs.registry.invalidEntity) return false;
	const lowered = ecrs.context.findComponent!(doir.components.lowering.Lowered)(*state.store, entity);
	if (lowered is null) return false;
	foreach (ref item; fp.dynarray.slice(lowered.entries))
		if (item.effect.related[0] == state.target) return true;
	return false;
}

private bool verifyAfterPass(ref PassContext context, const(char)[] passName, ecrs.registry.EntityId scopeEntity) @trusted {
	const retired = RetiredQueryState(context.evaluation.store, context.target);
	doir.core.verify.VerifyOptions opts;
	opts.site = context.edgeSite;
	opts.passName = passName;
	opts.targetIndex = cast(uint) context.targetIndex;
	if (context.target != ecrs.registry.invalidEntity) {
		opts.isRetired = &isRetiredForTarget;
		opts.retiredContext = &retired;
	}
	return doir.core.verify.verifyScope(*context.evaluation, scopeEntity, opts);
}


// --- built-in semantic checks ------------------------------------------------

// wrapper: satisfies `CompilerCheckFn` protocol for compiler-provided no-op legacy checks
private bool builtinNoopCheck(ref doir.query.QueryEngine, ref doir.core.evaluation.Evaluation, ecrs.registry.EntityId, ecrs.registry.EntityId) {
	return true;
}

private bool builtinFunctionArityCheck(ref doir.query.QueryEngine, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId, ecrs.registry.EntityId entity) {
	auto store = evaluation.store;
	const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, entity);
	if (call is null) return true;
	immutable callee = doir.core.types.through(*store, call.callee);
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, callee);
	if (declared is null) return true;
	immutable fnType = doir.core.types.through(*store, declared.type);
	if (doir.core.types.shapeOf(*store, fnType) != doir.core.types.Shape.function_) return true;
	const paramsComp = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, fnType);
	const argsComp = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, entity);
	const formal = paramsComp is null ? null : fp.dynarray.slice(paramsComp.related);
	immutable actualCount = argsComp is null ? 0 : fp.dynarray.size(argsComp.related);
	immutable deduced = doir.core.resolution.builtinNamed(evaluation, "deduced_type");
	immutable packType = doir.core.resolution.builtinNamed(evaluation, "pack");
	size_t minArgs = 0, maxArgs = 0;
	bool variadic = false;
	foreach (parameter; formal) {
		const parameterType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, parameter);
		const writtenType = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(*store, parameter);
		immutable resolved = parameterType is null ? ecrs.registry.invalidEntity : doir.core.types.through(*store, parameterType.type);
		if (resolved == deduced) continue;
		if (resolved == packType || (parameterType is null && writtenType !is null && evaluation.strings !is null && doir.core.strings.text(*evaluation.strings, writtenType.name) == "pack")) {
			variadic = true;
			continue;
		}
		++maxArgs;
		immutable hasDefault = ecrs.context.hasComponent!(doir.core.components.ast.ConstantVal)(*store, parameter)
			|| ecrs.context.hasComponent!(doir.core.components.ast.LookupValue)(*store, parameter)
			|| ecrs.context.hasComponent!(doir.core.components.ast.Call)(*store, parameter)
			|| !doir.core.folding.valueOf(evaluation, parameter).isNull;
		if (!hasDefault) ++minArgs;
	}
	if (actualCount >= minArgs && (variadic || actualCount <= maxArgs)) return true;
	cast(void) doir.core.evaluation.report(evaluation, entity, diagnose.Kind.error, "L-Sema: call argument count does not match function parameter count (`functionArity`)", "pass the number of arguments required by the callee signature");
	return false;
}

private bool isCompilerEntityType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId type) {
	if (type == ecrs.registry.invalidEntity) return false;
	char[128] builtinBuf;
	char[256] stdBuf;
	return doir.core.profile.builtinPath(evaluation, type, builtinBuf) == "entity"
		|| doir.core.folding.stdPath(evaluation, type, stdBuf) == "meta.entity";
}

private size_t countErrors(ref const doir.core.evaluation.Evaluation evaluation) {
	size_t count = 0;
	foreach (ref item; fp.dynarray.slice(evaluation.diagnostics))
		if (item.kind == diagnose.Kind.error) ++count;
	return count;
}


// --- tests -------------------------------------------------------------------

version(unittest) {
	private size_t testPassRuns = 0;
	private size_t testConvergeLimit = 3;

	private PassOutcome testCountPass(ref PassContext, ref bool) @nogc nothrow {
		++testPassRuns;
		return PassOutcome.done;
	}

	private PassOutcome testConvergingPass(ref PassContext, ref bool changed) @nogc nothrow {
		++testPassRuns;
		if (testPassRuns < testConvergeLimit) changed = true;
		return PassOutcome.done;
	}

	private PassOutcome testDivergingPass(ref PassContext, ref bool changed) @nogc nothrow {
		++testPassRuns;
		changed = true;
		return PassOutcome.done;
	}
}

@system unittest { // schedule parser handles empty, combinators, camelCase aliases, and rejects malformed inputs
	ScheduleAst ast;
	scope(exit) free(ast);

	assert(parseSchedule("", ast), "empty string parses");
	assert(ast.nodes[ast.root].kind == NodeKind.empty, "empty root kind");

	assert(parseSchedule("  \t\n ", ast), "whitespace parses");
	assert(ast.nodes[ast.root].kind == NodeKind.empty, "whitespace root kind");

	assert(parseSchedule("inline_functions", ast), "bare pass name parses");
	assert(ast.nodes[ast.root].kind == NodeKind.pass, "bare pass kind");
	assert(ast.nodes[ast.root].name == "inline_functions", "bare pass name matches");

	assert(parseSchedule("sequential(depthFirst(a), breadth_first(b), parallel(c, untilStable(d)))", ast), "nested combinators parse");
	assert(ast.nodes[ast.root].kind == NodeKind.sequential, "outer sequential");
	assert(ast.nodes[ast.root].childCount == 3, "three sequential children");

	assert(!parseSchedule("sequential(", ast), "unclosed paren rejected");
	assert(!parseSchedule("depth_first(a, b)", ast), "binary depth_first rejected");
	assert(!parseSchedule("until_stable()", ast), "empty until_stable rejected");
	assert(!parseSchedule("unknown_comb(a)", ast), "unknown combinator rejected");
	assert(!parseSchedule("a b", ast), "trailing token rejected");
}

@system unittest { // runSchedule executes registered passes, converges until_stable, caps divergence, and reports unknown passes
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto evaluation = doir.core.evaluation.Evaluation(&store);
	scope(exit) doir.core.evaluation.free(evaluation);

	PassRegistry registry;
	scope(exit) free(registry);
	assert(registerCompilerPass(registry, "step", &testCountPass), "register step");
	assert(registerCompilerPass(registry, "converge", &testConvergingPass), "register converge");
	assert(registerCompilerPass(registry, "diverge", &testDivergingPass), "register diverge");

	PassContext context;
	context.evaluation = &evaluation;
	context.edgeSite = ecrs.context.addEntity(store);

	bool changed = false;
	testPassRuns = 0;
	assert(runSchedule(registry, context, "sequential(step, parallel(step, step))", changed) == PassOutcome.done, "sequential + parallel runs");
	assert(testPassRuns == 3, "three invocations");
	assert(!changed, "no change signaled");

	testPassRuns = 0;
	testConvergeLimit = 3;
	assert(runSchedule(registry, context, "until_stable(converge)", changed) == PassOutcome.done, "until_stable converges");
	assert(testPassRuns == 3, "stopped on third iteration");
	assert(changed, "mutation signaled");

	testPassRuns = 0;
	changed = false;
	assert(runSchedule(registry, context, "until_stable(diverge)", changed) == PassOutcome.failed, "divergent until_stable fails");
	assert(testPassRuns == maxFixedPointIterations, "capped at maxFixedPointIterations");
	assert(countErrors(evaluation) == 1, "reported convergence error");

	assert(runSchedule(registry, context, "missing_pass", changed) == PassOutcome.failed, "unknown pass fails");
	assert(countErrors(evaluation) == 2, "reported unknown pass error");
}
