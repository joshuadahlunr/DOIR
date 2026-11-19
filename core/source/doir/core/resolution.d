/// Name and alias resolution (Part II §3): each `Lookup*` a declaration holds stood in for by the entity-valued component it names, found once, in any order (`R-Order`).
///
/// A path's first segment walks the scope chain outward (`R-Unqual`): each enclosing block, a function body's parameters (`R-Param`), the root of the declaration's level, then the roots of the levels below, nearest first, where only namespaces are found except at the builtin block, the last.
/// Its later segments are sought only inside the block the one before names (`R-Qual`), across every namespace of that name in one block (`R-Merge`).
/// An alias is followed where it is used (`A-Res`), so an alias to nothing is an error only at a use, and a chain back to itself is a cycle (`Q-Cycle`).
/// A block's names are indexed the first time something looks in it, which is when two declarations of one name, other than namespaces, are reported (`WF-Unique`).
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// static import doir.core.parse;
/// static import doir.core.positions;
/// static import doir.core.strings;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// doir.core.positions.Positions positions;
/// scope(exit) doir.core.positions.free(positions);
/// immutable root = doir.core.parse.parse(store, strings, positions, "x : T = 1\nT : type = {}\n").get.root;
/// auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(doir.core.evaluation.addLevel(evaluation, root));
/// immutable x = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, root).related[0];
/// assert(resolveDeclaration(evaluation, x, null));
/// assert(ecrs.context.getComponent!(doir.core.components.ast.TypeOf)(store, x).type == ecrs.context.getComponent!(doir.core.components.ast.Block)(store, root).related[1]);
/// ---
module doir.core.resolution;

static import std.algorithm.sorting;
static import std.typecons;

static import fp.algorithms;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;
version(unittest) static import fp.testing;
version(unittest) static import fp.tree;

static import diagnose;

static import ecrs.context;
static import ecrs.relation;
static import ecrs.tree;

static import doir.core.limits;
static import doir.core.locations;
static import doir.core.strings;
static import doir.core.evaluation;
static import doir.core.diagnostics;
static import doir.core.components.ast;
static import doir.core.components.semantics;

public import ecrs.registry : EntityId, invalidEntity;

@nogc nothrow:


// --- types -------------------------------------------------------------------

/// How a lookup went.
enum Outcome : ubyte {
	found, /// `entity` is what the name names.
	missing, /// Nothing is named so where the lookup looked; the caller reports it.
	failed, /// It cannot be answered, already reported, or an allocation was refused (`Evaluation.refused`).
	pending, /// It may name what a file the core does not read yet declares, such as an import's (`roadmap.md` Phase 7).
}

/// What a lookup found.
struct Found {
	mixin ecrs.relation.Relates!"entity";
	Outcome outcome; /// How it went; `entity` is meaningful only when it is `found`.
}

private Found found(EntityId e) { return Found([e], Outcome.found); }

private doir.core.strings.StringId nameOf(ref const ecrs.context.Context store, EntityId e) {
	auto name = ecrs.context.findComponent!(doir.core.components.ast.Name)(store, e);
	return name is null ? doir.core.strings.unnamed : name.value;
}

private uint flagsOf(ref const ecrs.context.Context store, EntityId e) {
	auto flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(store, e);
	return flags is null ? 0 : flags.flags;
}

private bool isNamespace(ref const ecrs.context.Context store, EntityId e) {
	return (flagsOf(store, e) & doir.core.components.ast.Flags.Namespace) != 0;
}

private bool isFunctionType(ref const ecrs.context.Context store, EntityId e) {
	return ecrs.context.hasComponent!(doir.core.components.ast.TypeDefinition)(store, e) && ecrs.context.hasComponent!(doir.core.components.ast.FunctionInputs)(store, e) && !ecrs.context.hasComponent!(doir.core.components.ast.Call)(store, e);
}


// --- the name index ----------------------------------------------------------

/// The message and hint of a `WF-Unique` clash, and of one between namespaces that merge (`R-Merge`).
enum uniqueHint = "rename one of them; only namespaces may share a name in one block, and they merge (R-Merge)";

/// Ditto
enum mergedHint = "rename or remove one of them; namespaces of one name in one block merge into one, which may declare each name once";

private struct Named {
	doir.core.strings.StringId name;
	size_t index;
	EntityId entity;
}

// Reports `later` as a second declaration of a name `earlier` declares; `merged` names the namespace both are in when they meet through a merge.
private void reportClash(ref doir.core.evaluation.Evaluation evaluation, EntityId earlier, EntityId later, EntityId merged) {
	char* message = null;
	scope(exit) fp.string.free(message);
	const spelled = evaluation.strings is null ? "this name" : doir.core.strings.text(*evaluation.strings, nameOf(*evaluation.store, later));
	// A body's declarations are its bindings, each bound exactly once (SSA).
	auto parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*evaluation.store, later);
	auto type = parent is null ? null : ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, parent.parent);
	immutable inBody = type !is null && isFunctionType(*evaluation.store, type.type) && ecrs.context.hasComponent!(doir.core.components.ast.Block)(*evaluation.store, parent.parent);
	immutable built = fp.string.concatenate(message, "WF-Unique: `") && fp.string.concatenate(message, spelled)
		&& fp.string.concatenate(message, merged == invalidEntity ? "` is declared twice in one block" : "` is declared twice in one namespace, whose declarations merge (R-Merge)")
		&& (!inBody || fp.string.concatenate(message, "; a binding is bound exactly once, never reassigned (SSA)"));
	immutable doir.core.diagnostics.Related[1] first = [doir.core.diagnostics.Related([earlier], "it is first declared here")];
	if (!built) {
		evaluation.refused = true;
		return;
	}
	cast(void) doir.core.evaluation.report(evaluation, later, diagnose.Kind.error, fp.string.slice(message), merged == invalidEntity ? uniqueHint : mergedHint, first[]); // a refusal sets `refused`
}

// Reports every name of `index` declared twice: across non-namespaces in one block, or inside the namespaces of one name that merge.
// bounded: the nesting of merged namespaces, which `IL-Nest` bounds, through `indexOf`
private void checkUnique(ref doir.core.evaluation.Evaluation evaluation, const(EntityId)[] index, size_t depth) {
	auto store = evaluation.store;
	for (size_t i = 0; i < index.length;) {
		size_t j = i + 1;
		while (j < index.length && nameOf(*store, index[j]) == nameOf(*store, index[i])) ++j;
		bool allNamespaces = true;
		foreach (e; index[i .. j]) allNamespaces &= isNamespace(*store, e);
		if (!allNamespaces) foreach (e; index[i + 1 .. j]) reportClash(evaluation, index[i], e, invalidEntity);
		else if (j - i > 1) checkMerged(evaluation, index[i .. j], depth);
		i = j;
	}
}

// Reports a name two namespaces of `group`, which merge, both declare.
// bounded: the nesting of merged namespaces, which `IL-Nest` bounds, through `indexOf`
private void checkMerged(ref doir.core.evaluation.Evaluation evaluation, const(EntityId)[] group, size_t depth) {
	foreach (k, a; group)
		foreach (b; group[k + 1 .. $]) {
			auto inA = indexOf(evaluation, a, depth + 1), inB = indexOf(evaluation, b, depth + 1);
			foreach (e; inB) {
				immutable at = fp.algorithms.lowerBound!((x, n) => nameOf(*evaluation.store, x).value < n.value)(inA, nameOf(*evaluation.store, e));
				if (at < inA.length && nameOf(*evaluation.store, inA[at]) == nameOf(*evaluation.store, e) && !(isNamespace(*evaluation.store, inA[at]) && isNamespace(*evaluation.store, e)))
					reportClash(evaluation, inA[at], e, a);
			}
		}
}

// Builds `block`'s `NameIndex`; false on refusal, setting `refused`.
private bool buildIndex(ref doir.core.evaluation.Evaluation evaluation, EntityId block) {
	auto store = evaluation.store;
	auto entries = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, block);
	Named* named = null;
	scope(exit) fp.dynarray.free(named);
	if (entries !is null)
		foreach (i, e; fp.dynarray.slice(entries.related)) {
			immutable name = nameOf(*store, e);
			if (name != doir.core.strings.unnamed && !fp.dynarray.pushBack(named, Named(name, i, e))) {
				evaluation.refused = true;
				return false;
			}
		}
	std.algorithm.sorting.sort!((ref a, ref b) => a.name.value != b.name.value ? a.name.value < b.name.value : a.index < b.index)(fp.dynarray.slice(named));
	auto index = ecrs.context.ensureComponent!(doir.core.components.semantics.NameIndex)(*store, block);
	if (index is null || (fp.dynarray.length(named) && fp.dynarray.reserve(index.related, fp.dynarray.length(named)) is null)) {
		if (index !is null) cast(void) ecrs.context.removeComponent!(doir.core.components.semantics.NameIndex)(*store, block);
		evaluation.refused = true;
		return false;
	}
	foreach (n; fp.dynarray.slice(named)) cast(void) fp.dynarray.pushBack(index.related, n.entity); // reserved above
	return true;
}

// bounded: the nesting of merged namespaces, which `IL-Nest` bounds
/// The named entries of `block`, sorted by name, those of one name in lexical order; built the first time it is asked, when every name declared twice is reported (`WF-Unique`, `R-Merge`).
/// Returns an empty slice for a block with no entries, or on a refused allocation, which sets `evaluation.refused`.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// static import doir.core.parse;
/// static import doir.core.positions;
/// static import doir.core.strings;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// doir.core.positions.Positions positions;
/// scope(exit) doir.core.positions.free(positions);
/// immutable root = doir.core.parse.parse(store, strings, positions, "b : T\na : T\n").get.root;
/// auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(indexOf(evaluation, root).length == 2);
/// ---
const(EntityId)[] indexOf(ref doir.core.evaluation.Evaluation evaluation, EntityId block, size_t depth = 0) {
	assert(depth <= doir.core.limits.maxNesting + 1, "doir.core.resolution: namespaces merged deeper than IL-Nest allows");
	auto store = evaluation.store;
	if (!ecrs.context.hasComponent!(doir.core.components.semantics.NameIndex)(*store, block)) {
		if (!buildIndex(evaluation, block)) return null;
		checkUnique(evaluation, fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.semantics.NameIndex)(*store, block).related), depth);
	}
	return fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.semantics.NameIndex)(*store, block).related);
}

// The entries of `block` named `name`, in lexical order.
private const(EntityId)[] namedIn(ref doir.core.evaluation.Evaluation evaluation, EntityId block, doir.core.strings.StringId name) {
	auto index = indexOf(evaluation, block);
	auto store = evaluation.store;
	immutable from = fp.algorithms.lowerBound!((x, n) => nameOf(*store, x).value < n.value)(index, name);
	size_t to = from;
	while (to < index.length && nameOf(*store, index[to]) == name) ++to;
	return index[from .. to];
}


// --- aliases -----------------------------------------------------------------

/// How to fix a use of an alias to nothing (`A-Res`).
enum absentHint = "declare what the alias names, or point the alias at a declaration that exists";

// Reports at `subject` that it uses `alias_`, whose referent `target` names nothing (A-Res).
private void reportAbsent(ref doir.core.evaluation.Evaluation evaluation, EntityId subject, EntityId alias_) {
	char* message = null;
	scope(exit) fp.string.free(message);
	immutable target = ecrs.context.getComponent!(doir.core.components.ast.LookupAlias)(*evaluation.store, alias_).name;
	const spelled = evaluation.strings is null ? "its target" : doir.core.strings.text(*evaluation.strings, target);
	if (!fp.string.concatenate(message, "A-Res: this uses an alias of `") || !fp.string.concatenate(message, spelled) || !fp.string.concatenate(message, "`, which no declaration visible from the alias declares")) {
		evaluation.refused = true;
		return;
	}
	immutable doir.core.diagnostics.Related[1] at = [doir.core.diagnostics.Related([alias_], "the alias is declared here, naming what does not exist")];
	cast(void) doir.core.evaluation.report(evaluation, subject, diagnose.Kind.error, fp.string.slice(message), absentHint, subject == alias_ ? null : at[]); // a refusal sets `refused`
}

// bounded: `IL-Chain`, through `doir.core.evaluation.begin`
/// What `e` stands for once every alias on the way is followed (`A-Res`, `A-Transparent`): `e` itself unless it is an alias.
/// An alias is resolved the first time it is used, from where it is declared; one whose referent does not exist is reported at `subject`, the use, and one whose chain returns to itself is a `Q-Cycle`.
/// The entities read go into `log` unless it is null.
/// Returns `Outcome.failed` for those, already reported, and on a refused allocation, which sets `evaluation.refused`.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable e = ecrs.context.addEntity(store);
/// assert(alpha(evaluation, e, e, null).entity == e);
/// ---
Found alpha(ref doir.core.evaluation.Evaluation evaluation, EntityId e, EntityId subject, doir.core.evaluation.ReadLog* log) {
	auto store = evaluation.store;
	if (!ecrs.context.hasComponent!(doir.core.components.ast.LookupAlias)(*store, e)) {
		auto direct = ecrs.context.findComponent!(doir.core.components.ast.Alias)(*store, e);
		return direct is null ? found(e) : alpha(evaluation, direct.target, subject, log);
	}
	final switch (doir.core.evaluation.begin(evaluation, e, doir.core.evaluation.Question.resolution)) {
		case doir.core.evaluation.Begun.answered: return alpha(evaluation, ecrs.context.getComponent!(doir.core.components.ast.Alias)(*store, e).target, subject, log);
		case doir.core.evaluation.Begun.failed: return Found([invalidEntity], Outcome.failed);
		case doir.core.evaluation.Begun.started: break;
	}
	auto target = lookup(evaluation, e, ecrs.context.getComponent!(doir.core.components.ast.LookupAlias)(*store, e).name, log);
	if (target.outcome == Outcome.missing) reportAbsent(evaluation, subject, e);
	Found result = target.outcome == Outcome.found ? Found([invalidEntity], Outcome.found) : Found([invalidEntity], target.outcome == Outcome.missing ? Outcome.failed : target.outcome);
	if (target.outcome == Outcome.found) {
		if (!ecrs.context.setComponent!(doir.core.components.ast.Alias)(*store, e, doir.core.components.ast.Alias([target.entity]))) {
			evaluation.refused = true;
			result = Found([invalidEntity], Outcome.failed);
		} else result = alpha(evaluation, target.entity, subject, log);
	}
	doir.core.evaluation.end(evaluation, e, doir.core.evaluation.Question.resolution, result.outcome == Outcome.found);
	return result;
}


// --- lookup ------------------------------------------------------------------

// The parameter of function type `functionType` named `name`, or invalid.
private EntityId parameterNamed(ref const ecrs.context.Context store, EntityId functionType, doir.core.strings.StringId name) {
	foreach (p; fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(store, functionType).related))
		if (nameOf(store, p) == name) return p;
	return invalidEntity;
}

// The function type of `f`, whose body encloses a lookup, so its parameters are seen there (R-Param); invalid if it is no function.
// It reports nothing: `f`'s own evaluation reports a type that names nothing, once.
// bounded: `IL-Chain`, through `alpha`
private EntityId functionTypeOf(ref doir.core.evaluation.Evaluation evaluation, EntityId f, doir.core.evaluation.ReadLog* log) {
	auto store = evaluation.store;
	if (!ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, f)) return invalidEntity;
	Found type = Found([invalidEntity], Outcome.missing);
	if (auto written = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, f)) type = found(written.type);
	else if (auto named = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(*store, f)) type = lookup(evaluation, f, named.name, log);
	if (type.outcome == Outcome.found) type = alpha(evaluation, type.entity, f, log);
	return type.outcome == Outcome.found && isFunctionType(*store, type.entity) ? type.entity : invalidEntity;
}

// Whether a block on the way out from `from` holds an import the core does not read yet, so a name it misses may be one the import declares.
private bool importsOnTheWay(ref doir.core.evaluation.Evaluation evaluation, EntityId from) {
	auto store = evaluation.store;
	auto import_ = doir.core.strings.find(*evaluation.strings, "std.import");
	if (import_ == doir.core.strings.unnamed) return false;
	EntityId at = from;
	foreach (climb; 0 .. doir.core.locations.maxClimb) {
		if (auto block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, at))
			foreach (e; fp.dynarray.slice(block.related))
				if (auto call = ecrs.context.findComponent!(doir.core.components.ast.LookupCall)(*store, e))
					if (call.name == import_) return true;
		auto parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, at);
		if (parent is null) return false;
		at = parent.parent;
	}
	return false;
}

// The entry named `name` of block `at`, or of any namespace of `at`'s name beside it in its block, which merge with it (R-Merge); invalid if none.
private EntityId mergedEntry(ref doir.core.evaluation.Evaluation evaluation, EntityId at, doir.core.strings.StringId name) {
	auto store = evaluation.store;
	if (!ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, at)) return invalidEntity;
	auto named = namedIn(evaluation, at, name);
	if (named.length) return named[0];
	auto parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, at);
	if (!isNamespace(*store, at) || parent is null || nameOf(*store, at) == doir.core.strings.unnamed) return invalidEntity;
	foreach (other; namedIn(evaluation, parent.parent, nameOf(*store, at)))
		if (other != at && isNamespace(*store, other) && ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, other)) {
			auto inOther = namedIn(evaluation, other, name);
			if (inOther.length) return inOther[0];
		}
	return invalidEntity;
}

// The first declaration named `name` on the scope chain of `from`, outward, then at the roots of the levels below (R-Unqual).
private Found lookupFirst(ref doir.core.evaluation.Evaluation evaluation, EntityId from, doir.core.strings.StringId name, doir.core.evaluation.ReadLog* log) {
	auto store = evaluation.store;
	EntityId child = from, at = from;
	foreach (climb; 0 .. doir.core.locations.maxClimb) {
		auto parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, at);
		if (parent is null) break;
		at = parent.parent;
		// A function type written in place sits outside the body of the declaration it types.
		auto type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, at);
		immutable part = type !is null && type.type == child;
		if (!part) {
			immutable inMerged = mergedEntry(evaluation, at, name);
			if (inMerged != invalidEntity) return found(inMerged);
			if (isFunctionType(*store, at)) {
				immutable p = parameterNamed(*store, at, name);
				if (p != invalidEntity) return found(p);
			}
			immutable functionType = isFunctionType(*store, at) ? invalidEntity : functionTypeOf(evaluation, at, log);
			if (functionType != invalidEntity) {
				immutable p = parameterNamed(*store, functionType, name);
				if (p != invalidEntity) return found(p);
			}
		}
		child = at;
	}
	immutable level = doir.core.evaluation.levelOf(evaluation, at);
	auto levels = fp.dynarray.slice(evaluation.levels);
	foreach (j; (level == fp.pointer.notFound ? 0 : level + 1) .. levels.length) {
		foreach (e; namedIn(evaluation, levels[j], name)) {
			if (j + 1 == levels.length) return found(e);
			// A lower level's root is seen only through its namespaces (R-Unqual).
			auto through = alpha(evaluation, e, from, log);
			if (through.outcome == Outcome.found && isNamespace(*store, through.entity)) return found(e);
		}
	}
	return Found([invalidEntity], importsOnTheWay(evaluation, from) ? Outcome.pending : Outcome.missing);
}

// The member named `name` of `e`, found by name in its block: inside every namespace of `e`'s name in that block (R-Merge), or else inside what `e` stands for (R-Qual).
private Found member(ref doir.core.evaluation.Evaluation evaluation, EntityId e, EntityId from, doir.core.strings.StringId name, doir.core.evaluation.ReadLog* log) {
	auto store = evaluation.store;
	auto parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, e);
	immutable merged = isNamespace(*store, e) && parent !is null && nameOf(*store, e) != doir.core.strings.unnamed;
	EntityId[1] alone = [e];
	const(EntityId)[] group = merged ? namedIn(evaluation, parent.parent, nameOf(*store, e)) : alone[];
	foreach (g; group) {
		auto through = alpha(evaluation, g, from, log);
		if (through.outcome != Outcome.found) return through;
		auto named = namedIn(evaluation, through.entity, name);
		if (named.length) return found(named[0]);
		if (isFunctionType(*store, through.entity)) {
			immutable p = parameterNamed(*store, through.entity, name);
			if (p != invalidEntity) return found(p);
		}
	}
	return Found([invalidEntity], Outcome.missing);
}

// bounded: `IL-Chain`, through `alpha`
/// Finds what the path `path`, written at `from`, names: its first segment on `from`'s scope chain (`R-Unqual`), each later one inside the block the one before names (`R-Qual`, `R-Merge`).
/// The result is the declaration named, not what it stands for; `alpha` follows an alias.
/// Returns `Outcome.missing` if a segment names nothing there, which the caller reports, `Outcome.pending` if an import the core does not read may declare it, and `Outcome.failed` if an alias on the way could not be followed, already reported, or an allocation was refused.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// static import doir.core.parse;
/// static import doir.core.positions;
/// static import doir.core.strings;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// doir.core.positions.Positions positions;
/// scope(exit) doir.core.positions.free(positions);
/// immutable root = doir.core.parse.parse(store, strings, positions, "a : namespace = {\n\tb : T\n}\n").get.root;
/// auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(doir.core.evaluation.addLevel(evaluation, root));
/// static import doir.core.components.ast;
/// immutable a = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, root).related[0];
/// assert(lookup(evaluation, a, doir.core.strings.intern(strings, "a.b"), null).outcome == Outcome.found);
/// assert(lookup(evaluation, a, doir.core.strings.intern(strings, "a.c"), null).outcome == Outcome.missing);
/// ---
Found lookup(ref doir.core.evaluation.Evaluation evaluation, EntityId from, doir.core.strings.StringId path, doir.core.evaluation.ReadLog* log) {
	assert(evaluation.strings !is null, "doir.core.resolution: resolving names with no strings to read them by");
	const text = doir.core.strings.text(*evaluation.strings, path);
	size_t start = 0;
	Found at = Found([invalidEntity], Outcome.missing);
	foreach (segment; 0 .. doir.core.limits.maxNesting + 1) {
		size_t end = start;
		while (end < text.length && text[end] != '.') ++end;
		immutable name = doir.core.strings.find(*evaluation.strings, text[start .. end]);
		if (name == doir.core.strings.unnamed) return segment == 0 && importsOnTheWay(evaluation, from) ? Found([invalidEntity], Outcome.pending) : Found([invalidEntity], Outcome.missing);
		at = segment == 0 ? lookupFirst(evaluation, from, name, log) : member(evaluation, at.entity, from, name, log);
		if (at.outcome != Outcome.found) return at;
		if (!doir.core.evaluation.read(evaluation, log, at.entity)) return Found([invalidEntity], Outcome.failed);
		if (end >= text.length) return at;
		start = end + 1;
	}
	return Found([invalidEntity], Outcome.missing);
}


// --- reporting ---------------------------------------------------------------

/// How to fix a name nothing on the scope chain declares (`R-Unqual`).
enum unqualifiedHint = "declare it in this block or one enclosing it, or name it through the namespace that declares it, as in `std.u8`; a lower level's root is seen only through its namespaces";

/// How to fix a later segment its block does not declare (`R-Qual`).
enum qualifiedHint = "declare it inside the block the path leads to, or write the path that leads to it; after the first segment a path is sought only inside that block";

// Whether a function type declared in a block on the way out from `from` has a parameter named `name`, which only its own functions' bodies see (R-Param).
private bool anotherFunctionsParameter(ref doir.core.evaluation.Evaluation evaluation, EntityId from, doir.core.strings.StringId name) {
	auto store = evaluation.store;
	EntityId at = from;
	foreach (climb; 0 .. doir.core.locations.maxClimb) {
		auto parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, at);
		if (parent is null) return false;
		at = parent.parent;
		if (auto block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, at))
			foreach (e; fp.dynarray.slice(block.related)) {
				EntityId type = e;
				if (!isFunctionType(*store, type))
					if (auto t = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, e)) type = t.type;
				if (isFunctionType(*store, type) && parameterNamed(*store, type, name) != invalidEntity) return true;
			}
	}
	return false;
}

// Whether `from` is inside a declaration of type `block`, which a call may or may not splice (C-Splice).
private bool insideBlockValue(ref doir.core.evaluation.Evaluation evaluation, EntityId from) {
	auto store = evaluation.store;
	EntityId at = from;
	foreach (climb; 0 .. doir.core.locations.maxClimb) {
		if (auto written = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(*store, at))
			if (doir.core.strings.text(*evaluation.strings, written.name) == "block") return true;
		auto parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, at);
		if (parent is null) return false;
		at = parent.parent;
	}
	return false;
}

/// Reports at `subject` that the path `path`, written at `from`, names nothing: `R-Unqual` if its first segment is missing, noting a parameter of another function's type (`R-Param`), else `R-Qual`.
/// A refused allocation loses the report and sets `evaluation.refused`.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import fp.dynarray;
/// static import doir.core.evaluation;
/// static import doir.core.parse;
/// static import doir.core.positions;
/// static import doir.core.strings;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// doir.core.positions.Positions positions;
/// scope(exit) doir.core.positions.free(positions);
/// immutable root = doir.core.parse.parse(store, strings, positions, "x : T\n").get.root;
/// auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// reportMissing(evaluation, root, root, doir.core.strings.intern(strings, "y"));
/// assert(fp.dynarray.length(evaluation.diagnostics) == 1);
/// ---
void reportMissing(ref doir.core.evaluation.Evaluation evaluation, EntityId subject, EntityId from, doir.core.strings.StringId path) {
	const text = doir.core.strings.text(*evaluation.strings, path);
	size_t first = 0;
	while (first < text.length && text[first] != '.') ++first;
	bool qualified = false;
	if (first < text.length) {
		immutable head = doir.core.strings.find(*evaluation.strings, text[0 .. first]);
		qualified = head != doir.core.strings.unnamed && lookupFirst(evaluation, from, head, null).outcome == Outcome.found;
	}
	immutable name = doir.core.strings.find(*evaluation.strings, text);
	immutable parameter = !qualified && name != doir.core.strings.unnamed && anotherFunctionsParameter(evaluation, from, name);
	immutable spliced = insideBlockValue(evaluation, from);
	char* message = null;
	scope(exit) fp.string.free(message);
	immutable built = fp.string.concatenate(message, qualified ? "R-Qual: the block `" : "R-Unqual: no declaration named `")
		&& (qualified ? fp.string.concatenate(message, text) && fp.string.concatenate(message, "` leads to declares none of its last segments") : fp.string.concatenate(message, text) && fp.string.concatenate(message, "` is visible here"))
		&& (!parameter || fp.string.concatenate(message, "; it is a parameter of another function's type, which only that function's body sees (R-Param)"))
		&& (!spliced || fp.string.concatenate(message, "; a block is resolved whether or not it runs (C-Splice)"));
	if (!built) {
		evaluation.refused = true;
		return;
	}
	cast(void) doir.core.evaluation.report(evaluation, subject, diagnose.Kind.error, fp.string.slice(message), qualified ? qualifiedHint : unqualifiedHint); // a refusal sets `refused`
}


// --- declarations ------------------------------------------------------------

/// The declaration of the builtin block's root named `name`, such as `type` or `deduced_type`, which a parameter's `deduced type` names (`D-Deduce`); invalid if there is no builtin block or no such declaration.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(builtinNamed(evaluation, "type") == invalidEntity);
/// ---
EntityId builtinNamed(ref doir.core.evaluation.Evaluation evaluation, const(char)[] name) {
	auto levels = fp.dynarray.slice(evaluation.levels);
	if (levels.length == 0 || evaluation.strings is null) return invalidEntity;
	immutable id = doir.core.strings.find(*evaluation.strings, name);
	if (id == doir.core.strings.unnamed) return invalidEntity;
	auto named = namedIn(evaluation, levels[$ - 1], id);
	return named.length ? named[0] : invalidEntity;
}

/// How to fix `std.types.self` outside a type definition (`TF-Self`).
enum selfHint = "use std.types.self only inside a type definition's braces, where it names that type, as in `next : self_pointer` with `self_pointer : type = std.types.pointer(std.types.self)`";

// Whether `e` is std's `self`, the bodyless `types.self : type` that TF-Self resolves in place.
private bool isSelf(ref doir.core.evaluation.Evaluation evaluation, EntityId e) {
	auto store = evaluation.store;
	if (evaluation.strings is null || nameOf(*store, e) != doir.core.strings.find(*evaluation.strings, "self") || ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, e)) return false;
	auto parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, e);
	if (parent is null || nameOf(*store, parent.parent) != doir.core.strings.find(*evaluation.strings, "types")) return false;
	auto above = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, parent.parent);
	return above !is null && nameOf(*store, above.parent) == doir.core.strings.find(*evaluation.strings, "std");
}

// The type definition enclosing `from`, which `std.types.self` names there (TF-Self); invalid if none does.
private EntityId enclosingType(ref doir.core.evaluation.Evaluation evaluation, EntityId from) {
	auto store = evaluation.store;
	EntityId at = from;
	foreach (climb; 0 .. doir.core.locations.maxClimb) {
		auto parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, at);
		if (parent is null) return invalidEntity;
		at = parent.parent;
		if (ecrs.context.hasComponent!(doir.core.components.ast.TypeDefinition)(*store, at) && ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, at) && !isFunctionType(*store, at)) return at;
	}
	return invalidEntity;
}

// Resolves the path `name` written at `from` to what it stands for, reporting at `subject` what is missing; std's `self` stands for the type being defined (TF-Self).
private Found resolveName(ref doir.core.evaluation.Evaluation evaluation, EntityId from, EntityId subject, doir.core.strings.StringId name, doir.core.evaluation.ReadLog* log) {
	auto named = lookup(evaluation, from, name, log);
	if (named.outcome == Outcome.missing) {
		reportMissing(evaluation, subject, from, name);
		return Found([invalidEntity], Outcome.failed);
	}
	if (named.outcome != Outcome.found) return named;
	auto target = alpha(evaluation, named.entity, subject, log);
	if (target.outcome != Outcome.found || !isSelf(evaluation, target.entity)) return target;
	immutable defined = enclosingType(evaluation, from);
	if (defined != invalidEntity) return found(defined);
	cast(void) doir.core.evaluation.report(evaluation, subject, diagnose.Kind.error, "TF-Self: std.types.self names the type being defined, and no type definition encloses this", selfHint); // a refusal sets `refused`
	return Found([invalidEntity], Outcome.failed);
}

// bounded: `IL-Chain`, through `alpha`
/// The type `e` is declared with, resolved and followed through aliases (`A-Res`), and written as its `TypeOf`: `pending` for `_`, which deduction decides (`D-Return`), and the builtin `deduced_type` for `deduced type`.
/// Returns what `resolveName` does for a type that names nothing, reported at `subject`.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable e = ecrs.context.addEntity(store);
/// assert(resolveType(evaluation, e, e, null).outcome == Outcome.missing);
/// ---
Found resolveType(ref doir.core.evaluation.Evaluation evaluation, EntityId e, EntityId subject, doir.core.evaluation.ReadLog* log) {
	auto store = evaluation.store;
	if (auto type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, e)) return alpha(evaluation, type.type, subject, log);
	auto written = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(*store, e);
	if (written is null) return Found([invalidEntity], Outcome.missing);
	const text = doir.core.strings.text(*evaluation.strings, written.name);
	if (text == "_") return Found([invalidEntity], Outcome.pending);
	Found type = text == doir.core.components.ast.deducedTypeName ? found(builtinNamed(evaluation, "deduced_type")) : resolveName(evaluation, e, subject, written.name, log);
	if (type.outcome == Outcome.found && type.entity == invalidEntity) return Found([invalidEntity], Outcome.missing);
	if (type.outcome == Outcome.found && !ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(*store, e, doir.core.components.ast.TypeOf([type.entity]))) {
		evaluation.refused = true;
		return Found([invalidEntity], Outcome.failed);
	}
	return type;
}

// Resolves the parameters' types and the return type of function type `f`; false if one names nothing, reported.
private bool resolveFunctionType(ref doir.core.evaluation.Evaluation evaluation, EntityId f, doir.core.evaluation.ReadLog* log) {
	auto store = evaluation.store;
	bool resolved = true;
	auto parameters = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(*store, f).related);
	foreach (p; parameters)
		resolved = resolveType(evaluation, p, p, log).outcome != Outcome.failed && resolved;
	// Only a run of trailing parameters may have defaults, so a call omits a suffix of them (F-Default).
	EntityId defaulted = invalidEntity;
	foreach (p; parameters) {
		immutable has = ecrs.context.hasComponent!(doir.core.components.ast.ConstantVal)(*store, p) || ecrs.context.hasComponent!(doir.core.components.ast.LookupValue)(*store, p);
		if (has) defaulted = p;
		else if (defaulted != invalidEntity) {
			immutable doir.core.diagnostics.Related[1] earlier = [doir.core.diagnostics.Related([defaulted], "this parameter has a default, and one without follows it")];
			cast(void) doir.core.evaluation.report(evaluation, p, diagnose.Kind.error, "F-Default: only a run of trailing parameters may have defaults, and this one follows a parameter that has one", "give this parameter a default too, or move the defaulted parameters after it", earlier[]); // a refusal sets `refused`
			resolved = false;
			break;
		}
	}
	auto returned = ecrs.context.findComponent!(doir.core.components.ast.LookupFunctionReturn)(*store, f);
	if (returned is null || ecrs.context.hasComponent!(doir.core.components.ast.FunctionReturn)(*store, f) || doir.core.strings.text(*evaluation.strings, returned.name) == "_") return resolved;
	immutable name = returned.name;
	// A parameter named in the function type's own return type is that parameter (R-Param).
	immutable own = parameterNamed(*store, f, name);
	auto type = own != invalidEntity ? found(own) : resolveName(evaluation, f, f, name, log);
	if (type.outcome != Outcome.found) return resolved && type.outcome != Outcome.failed;
	if (ecrs.context.setComponent!(doir.core.components.ast.FunctionReturn)(*store, f, doir.core.components.ast.FunctionReturn([type.entity]))) return resolved;
	evaluation.refused = true;
	return false;
}

// Resolves the callee and arguments of call `e` (WF-Arg); false if one names nothing, reported.
private bool resolveCall(ref doir.core.evaluation.Evaluation evaluation, EntityId e, doir.core.evaluation.ReadLog* log) {
	auto store = evaluation.store;
	auto callee = resolveName(evaluation, e, e, ecrs.context.getComponent!(doir.core.components.ast.LookupCall)(*store, e).name, log);
	bool resolved = callee.outcome != Outcome.failed;
	auto inputs = doir.core.components.ast.FunctionInputs();
	bool owned = true;
	scope(exit) if (owned) inputs.finalize();
	if (auto written = ecrs.context.findComponent!(doir.core.components.ast.LookupFunctionInputs)(*store, e))
		foreach (name; fp.dynarray.slice(written.names.p)) {
			auto argument = resolveName(evaluation, e, e, name, log);
			resolved = argument.outcome != Outcome.failed && resolved;
			if (argument.outcome == Outcome.found && !fp.dynarray.pushBack(inputs.related, argument.entity)) {
				evaluation.refused = true;
				return false;
			}
		}
	if (!resolved || callee.outcome != Outcome.found || ecrs.context.hasComponent!(doir.core.components.ast.TypeDefinition)(*store, e)) return resolved;
	if (ecrs.context.setComponent!(doir.core.components.ast.Call)(*store, e, doir.core.components.ast.Call([callee.entity])) && ecrs.context.setComponent!(doir.core.components.ast.FunctionInputs)(*store, e, inputs)) {
		owned = false;
		return true;
	}
	evaluation.refused = true;
	return false;
}

/// Resolves every name `declaration` holds: its type, the parameters and return type of a function type it is or is written with, its callee and arguments, and a value written as a name, each standing in for its `Lookup*` (`R-Unqual`, `R-Qual`, `A-Res`).
/// Its block's names are indexed first, reporting any declared twice (`WF-Unique`).
/// The entities read go into `log` unless it is null.
/// Returns false if a name names nothing, which is reported, or on a refused allocation, which sets `evaluation.refused`.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(resolveDeclaration(evaluation, ecrs.context.addEntity(store), null));
/// ---
bool resolveDeclaration(ref doir.core.evaluation.Evaluation evaluation, EntityId declaration, doir.core.evaluation.ReadLog* log) {
	auto store = evaluation.store;
	if (auto parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, declaration)) cast(void) indexOf(evaluation, parent.parent); // a refusal sets `refused`
	bool resolved = resolveType(evaluation, declaration, declaration, log).outcome != Outcome.failed;
	if (isFunctionType(*store, declaration)) resolved = resolveFunctionType(evaluation, declaration, log) && resolved;
	if (auto type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, declaration)) {
		auto part = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, type.type);
		if (part !is null && part.parent == declaration && isFunctionType(*store, type.type)) resolved = resolveFunctionType(evaluation, type.type, log) && resolved;
	}
	if (ecrs.context.hasComponent!(doir.core.components.ast.LookupCall)(*store, declaration)) resolved = resolveCall(evaluation, declaration, log) && resolved;
	if (auto value = ecrs.context.findComponent!(doir.core.components.ast.LookupValue)(*store, declaration))
		resolved = resolveName(evaluation, declaration, declaration, value.name, log).outcome != Outcome.failed && resolved;
	return resolved && !evaluation.refused;
}


// --- tests -------------------------------------------------------------------

version(unittest) {
	static import doir.core.parse;
	static import doir.core.positions;

	// A parsed text in a store of its own, with an evaluation whose levels are its root then `lower` roots.
	private struct Fixture {
		ecrs.context.Context store;
		doir.core.strings.Strings strings;
		doir.core.positions.Positions positions;
		doir.core.evaluation.Evaluation evaluation;
		EntityId root;
	}

	private void setUp(ref Fixture f, const(char)[] text, const(string)[] lower = null) {
		f.store = ecrs.context.create();
		f.evaluation = doir.core.evaluation.Evaluation(&f.store, &f.strings, &f.positions);
		f.root = doir.core.parse.parse(f.store, f.strings, f.positions, text).get.root;
		assert(doir.core.evaluation.addLevel(f.evaluation, f.root));
		foreach (l; lower) assert(doir.core.evaluation.addLevel(f.evaluation, doir.core.parse.parse(f.store, f.strings, f.positions, l).get.root));
	}

	private void tearDown(ref Fixture f) {
		doir.core.evaluation.free(f.evaluation);
		doir.core.positions.free(f.positions);
		doir.core.strings.free(f.strings);
		ecrs.context.free(f.store);
	}

	// The entry of `block` at `path` of indices, each into the block the one before names.
	private EntityId at(ref Fixture f, EntityId block, scope const(size_t)[] path...) {
		foreach (i; path) block = ecrs.context.getComponent!(doir.core.components.ast.Block)(f.store, block).related[i];
		return block;
	}

	private EntityId typeOf(ref Fixture f, EntityId e) {
		auto type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(f.store, e);
		return type is null ? invalidEntity : type.type;
	}
}

unittest { // scopes: shadowing, forward references, parameters, merged namespaces and the levels below
	static immutable string[2] lowerLevels = ["hidden : type = {}\nlibrary : namespace = {}\n", "low_t : type = {}\ntype : type = {}\nnamespace : type = {}\n"];
	Fixture f;
	setUp(f, "x : T\nT : type = {}\nns : namespace = {\n\tT : type = {}\n\ty : T\n\tz : other.U\n}\nf : (P: type, a: P) -> P = {\n\tb : P\n}\nns : namespace = {\n\tw : T\n}\nother : namespace = {\n\tU : type = {}\n}\nlow : low_t\n",
		lowerLevels[]);
	scope(exit) tearDown(f);
	immutable T = at(f, f.root, 1), innerT = at(f, f.root, 2, 0), U = at(f, f.root, 5, 0);
	static immutable size_t[][7] declarations = [[0], [2, 1], [2, 2], [3], [3, 0], [4, 0], [6]];
	foreach (path; declarations) assert(resolveDeclaration(f.evaluation, at(f, f.root, path), null));
	assert(typeOf(f, at(f, f.root, 0)) == T, "a forward reference resolves (R-Order)");
	assert(typeOf(f, at(f, f.root, 2, 1)) == innerT, "an inner name shadows an outer one (R-Shadow)");
	assert(typeOf(f, at(f, f.root, 2, 2)) == U, "a path's later segments are sought inside its first (R-Qual)");
	immutable fType = typeOf(f, at(f, f.root, 3));
	immutable P = ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(f.store, fType).related[0];
	assert(typeOf(f, at(f, f.root, 3, 0)) == P, "a body sees its function's parameters (R-Param)");
	assert(ecrs.context.getComponent!(doir.core.components.ast.FunctionReturn)(f.store, fType).type == P, "the return type names a parameter");
	assert(typeOf(f, at(f, f.root, 4, 0)) == innerT, "namespaces of one name merge, so the first block's `T` is seen from the second (R-Merge)");
	assert(typeOf(f, at(f, f.root, 6)) != invalidEntity, "the builtin block, the lowest level, is seen whole");
	assert(fp.dynarray.length(f.evaluation.diagnostics) == 0);

	// A lower level's root is seen only through its namespaces (R-Unqual).
	immutable library = doir.core.strings.intern(f.strings, "library"), hidden = doir.core.strings.intern(f.strings, "hidden");
	assert(lookup(f.evaluation, f.root, library, null).outcome == Outcome.found);
	assert(lookup(f.evaluation, f.root, hidden, null).outcome == Outcome.missing);
}

unittest { // aliases: followed where used, missing referents reported at the use, and chains back to themselves a Q-Cycle
	Fixture f;
	setUp(f, "a : alias = b\nb : alias = a\ngood : alias = target\ntarget : type = {}\nmissing : alias = nowhere\nuse : good\nbad : missing\nloop : a\n");
	scope(exit) tearDown(f);
	immutable target = at(f, f.root, 3);
	assert(resolveDeclaration(f.evaluation, at(f, f.root, 5), null) && typeOf(f, at(f, f.root, 5)) == target, "a use reads through the alias (A-Transparent)");
	assert(fp.dynarray.length(f.evaluation.diagnostics) == 0, "an alias to nothing is no error until used (A-Res)");
	assert(!resolveDeclaration(f.evaluation, at(f, f.root, 6), null));
	auto absent = f.evaluation.diagnostics[0];
	assert(fp.string.startsWith(fp.string.slice(absent.message), "A-Res: ") && fp.string.slice(absent.hint) == absentHint);
	assert(absent.subject == at(f, f.root, 6) && absent.annotations[0].target == at(f, f.root, 4));
	assert(!resolveDeclaration(f.evaluation, at(f, f.root, 7), null));
	assert(fp.string.startsWith(fp.string.slice(f.evaluation.diagnostics[1].message), "Q-Cycle: the resolution of `a` needs the resolution of `b`"));
	assert(fp.dynarray.length(f.evaluation.diagnostics) == 2 && !resolveDeclaration(f.evaluation, at(f, f.root, 7), null) && fp.dynarray.length(f.evaluation.diagnostics) == 2, "a cycle is reported once");
}

unittest { // reports: an unknown name, a missing later segment, another function's parameter, a name declared twice, merged members declared twice
	Fixture f;
	setUp(f, "x : nowhere\nns : namespace = {}\ny : ns.inside\nunary_t : type = (n: T) -> T\ng : (v: T) -> T = {\n\t_ : n\n}\nd : T\nd : T\ns : namespace = {\n\tm : T\n}\ns : namespace = {\n\tm : T\n}\nT : type = {}\n");
	scope(exit) tearDown(f);
	assert(!resolveDeclaration(f.evaluation, at(f, f.root, 0), null));
	assert(!resolveDeclaration(f.evaluation, at(f, f.root, 2), null));
	assert(!resolveDeclaration(f.evaluation, at(f, f.root, 4, 0), null));
	auto d = fp.dynarray.slice(f.evaluation.diagnostics);
	assert(d.length == 5, "the root's index reports its two clashes when first built, before the three names");
	assert(fp.string.slice(d[0].message) == "WF-Unique: `d` is declared twice in one block" && fp.string.slice(d[0].hint) == uniqueHint);
	assert(d[0].subject == at(f, f.root, 6) && d[0].annotations[0].target == at(f, f.root, 5) && fp.string.slice(d[0].annotations[0].message) == "it is first declared here");
	assert(fp.string.startsWith(fp.string.slice(d[1].message), "WF-Unique: `m` is declared twice in one namespace, whose declarations merge (R-Merge)") && fp.string.slice(d[1].hint) == mergedHint);
	assert(fp.string.slice(d[2].message) == "R-Unqual: no declaration named `nowhere` is visible here" && fp.string.slice(d[2].hint) == unqualifiedHint);
	assert(fp.string.startsWith(fp.string.slice(d[3].message), "R-Qual: ") && fp.string.slice(d[3].hint) == qualifiedHint);
	assert(fp.string.slice(d[4].message) == "R-Unqual: no declaration named `n` is visible here; it is a parameter of another function's type, which only that function's body sees (R-Param)");
}

unittest { // pastes: the declarations land in the includer's block after the paste, keyed there and located in their own file
	static import fp.io;
	static import doir.core.paste;
	static import doir.core.locations;
	static import doir.core.components.source;
	static __gshared const(char)[] pastedText = "p : T = 1\nq : T = 2\n";
	static std.typecons.Nullable!(char*) readPasted(const(char)[] path) @nogc nothrow {
		assert(path == "dir/pasted.doir");
		return fp.string.clone(pastedText);
	}
	Fixture f;
	setUp(f, "path : c = \"pasted.doir\"\n_ : T = compiler.paste_file(path)\nlast : T\n");
	scope(exit) tearDown(f);
	assert(doir.core.evaluation.addFile(f.evaluation, f.root, "dir/main.doir", fp.string.clone("x").get));
	f.evaluation.readFile = &readPasted;
	assert(doir.core.paste.pasteFiles(f.evaluation, f.root) && fp.dynarray.length(f.evaluation.diagnostics) == 0);
	auto entries = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(f.store, f.root).related);
	assert(entries.length == 5 && nameOf(f.store, entries[2]) == doir.core.strings.find(f.strings, "p") && nameOf(f.store, entries[3]) == doir.core.strings.find(f.strings, "q"));
	assert(ecrs.context.getComponent!(doir.core.components.ast.Parent)(f.store, entries[2]).parent == f.root);
	foreach (i; 1 .. entries.length)
		assert(doir.core.positions.precedes(f.positions, ecrs.context.getComponent!(doir.core.components.source.LexicalPosition)(f.store, entries[i - 1]).at, ecrs.context.getComponent!(doir.core.components.source.LexicalPosition)(f.store, entries[i]).at), "pasted declarations are keyed as if written there (C-Order)");
	immutable q = doir.core.locations.rootRange(f.store, entries[3]).get;
	assert(pastedText[q.start .. q.end] == "q : T = 2" && fp.string.slice(doir.core.evaluation.fileOf(f.evaluation, q.root).path) == "dir/pasted.doir");
	assert(lookup(f.evaluation, entries[4], doir.core.strings.find(f.strings, "q"), null).entity == entries[3], "pasted names are the block's own");
	assert(doir.core.paste.pasteFiles(f.evaluation, f.root) && fp.dynarray.length(ecrs.context.getComponent!(doir.core.components.ast.Block)(f.store, f.root).related) == 5, "no paste runs twice");
}

unittest { // seeded: lookups through random nested namespaces agree with a model of the scope chain (R-Unqual, R-Qual, R-Shadow)
	static import fp.algorithms;
	enum nodeCount = 24, names = 4;
	static immutable string[names] spelled = ["a", "b", "c", "d"];
	auto random = fp.algorithms.createRandom(0x5C0E);
	foreach (round; 0 .. 60) {
		// The model: node i, a namespace below `parent[i]`, named `name[i]`, unique among its siblings; node 0 is the root.
		size_t[nodeCount] parent, name;
		bool[names][nodeCount] taken;
		size_t count = 1;
		while (count < nodeCount) {
			immutable p = fp.algorithms.randomBelow(random, count), n = fp.algorithms.randomBelow(random, names);
			if (taken[p][n]) continue;
			taken[p][n] = true;
			parent[count] = p;
			name[count] = n;
			++count;
		}
		// Writes node i and its children in preorder, the order the parse creates them in.
		char* text = null;
		scope(exit) fp.string.free(text);
		size_t[nodeCount] order;
		size_t written = 0;
		void write(size_t i, size_t depth) @nogc nothrow {
			order[written++] = i;
			if (i != 0) {
				foreach (k; 1 .. depth) assert(fp.string.concatenate(text, "\t"));
				assert(fp.string.concatenate(text, spelled[name[i]]) && fp.string.concatenate(text, " : namespace = {\n"));
			}
			foreach (c; 1 .. nodeCount) if (parent[c] == i) write(c, depth + 1);
			if (i != 0) {
				foreach (k; 1 .. depth) assert(fp.string.concatenate(text, "\t"));
				assert(fp.string.concatenate(text, "}\n"));
			}
		}
		write(0, 0);
		Fixture f;
		setUp(f, fp.string.slice(text));
		scope(exit) tearDown(f);
		EntityId[nodeCount] entity;
		alias Tree = ecrs.tree.View!(doir.core.components.ast.Block, doir.core.limits.maxNesting + 1);
		size_t k = 0;
		foreach (e; fp.tree.nodes!(fp.tree.Order.preorder)(Tree(&f.store), f.root)) entity[order[k++]] = e;
		assert(k == nodeCount);
		foreach (query; 0 .. 40) {
			immutable from = fp.algorithms.randomBelow(random, nodeCount);
			immutable first = fp.algorithms.randomBelow(random, names), second = fp.algorithms.randomBelow(random, names);
			immutable twoSegments = fp.algorithms.randomBelow(random, 2) == 1;
			// The model's first segment: the nearest enclosing block, from `from`'s own, with a child of that name.
			size_t expected = fp.pointer.notFound;
			for (size_t scope_ = from;; scope_ = parent[scope_]) {
				foreach (c; 1 .. nodeCount) if (parent[c] == scope_ && name[c] == first) expected = c;
				if (expected != fp.pointer.notFound || scope_ == 0) break;
			}
			if (twoSegments && expected != fp.pointer.notFound) {
				size_t inside = fp.pointer.notFound;
				foreach (c; 1 .. nodeCount) if (parent[c] == expected && name[c] == second) inside = c;
				expected = inside;
			}
			char* path = null;
			scope(exit) fp.string.free(path);
			assert(fp.string.concatenate(path, spelled[first]) && (!twoSegments || (fp.string.concatenate(path, ".") && fp.string.concatenate(path, spelled[second]))));
			// A lookup from inside node `from` starts in its block: from a declaration it contains.
			immutable within = from == 0 ? f.root : entity[from];
			auto inside = ecrs.context.getComponent!(doir.core.components.ast.Block)(f.store, within);
			immutable start = fp.dynarray.length(inside.related) ? inside.related[0] : invalidEntity;
			if (start == invalidEntity) continue;
			auto got = lookup(f.evaluation, start, doir.core.strings.intern(f.strings, fp.string.slice(path)), null);
			if (expected == fp.pointer.notFound) assert(got.outcome == Outcome.missing);
			else assert(got.outcome == Outcome.found && got.entity == entity[expected]);
		}
	}
}

unittest { // std.types.self names the enclosing type definition, and outside one is TF-Self
	Fixture f;
	setUp(f, "std : namespace = {\n\ttypes : namespace = {\n\t\tself : type\n\t}\n}\nnode : type = {\n\tnext : std.types.self\n}\nloose : std.types.self\ntype : type = {}\n");
	scope(exit) tearDown(f);
	immutable node = at(f, f.root, 1);
	assert(resolveDeclaration(f.evaluation, at(f, f.root, 1, 0), null) && typeOf(f, at(f, f.root, 1, 0)) == node);
	assert(!resolveDeclaration(f.evaluation, at(f, f.root, 2), null));
	auto d = f.evaluation.diagnostics[0];
	assert(fp.string.startsWith(fp.string.slice(d.message), "TF-Self: ") && fp.string.slice(d.hint) == selfHint && d.subject == at(f, f.root, 2));
}
