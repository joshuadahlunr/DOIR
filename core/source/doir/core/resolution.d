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
/// immutable candidate = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, root).related[0];
/// assert(resolveDeclaration(evaluation, candidate, null));
/// assert(ecrs.context.getComponent!(doir.core.components.ast.TypeOf)(store, candidate).type == ecrs.context.getComponent!(doir.core.components.ast.Block)(store, root).related[1]);
/// ---
module doir.core.resolution;

static import diagnose;
static import doir.core.components.ast;
static import doir.core.components.semantics;
static import doir.core.diagnostics;
static import doir.core.evaluation;
static import doir.core.limits;
static import doir.core.locations;
static import doir.core.strings;
static import doir.core.types;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;
static import ecrs.tree;
static import fp.algorithms;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;
static import std.algorithm.sorting;
static import std.typecons;

version(unittest) static import fp.testing;
version(unittest) static import fp.tree;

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

private Found found(ecrs.registry.EntityId entity) { return Found([entity], Outcome.found); }

private doir.core.strings.StringId nameOf(ref const ecrs.context.Context store, ecrs.registry.EntityId entity) {
	auto name = ecrs.context.findComponent!(doir.core.components.ast.Name)(store, entity);
	return name is null ? doir.core.strings.unnamed : name.value;
}

private ulong flagsOf(ref const ecrs.context.Context store, ecrs.registry.EntityId entity) {
	auto flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(store, entity);
	return flags is null ? 0 : flags.flags;
}

private bool isNamespace(ref const ecrs.context.Context store, ecrs.registry.EntityId entity) {
	return (flagsOf(store, entity) & doir.core.components.ast.Flags.Namespace) != 0;
}

private bool isFunctionType(ref const ecrs.context.Context store, ecrs.registry.EntityId entity) {
	return ecrs.context.hasComponent!(doir.core.components.ast.TypeDefinition)(store, entity) && ecrs.context.hasComponent!(doir.core.components.ast.FunctionInputs)(store, entity) && !ecrs.context.hasComponent!(doir.core.components.ast.Call)(store, entity);
}


// --- the name index ----------------------------------------------------------

/// The message and hint of a `WF-Unique` clash, and of one between namespaces that merge (`R-Merge`).
enum uniqueHint = "rename one of them; only namespaces may share a name in one block, and they merge (R-Merge)";

/// Ditto
enum mergedHint = "rename or remove one of them; namespaces of one name in one block merge into one, which may declare each name once";

private struct Named {
	doir.core.strings.StringId name;
	size_t index;
	ecrs.registry.EntityId entity;
}

// Whether `first` and `second` are duplicate aliases to the same underlying entity from repeated imports (`I-Import`).
private bool sameImportedTarget(ref const ecrs.context.Context store, ecrs.registry.EntityId first, ecrs.registry.EntityId second) {
	if (!ecrs.context.hasComponent!(doir.core.components.semantics.ImportProxy)(store, first)
		&& !ecrs.context.hasComponent!(doir.core.components.semantics.ImportProxy)(store, second))
		return false;
	return doir.core.types.through(store, first) == doir.core.types.through(store, second);
}

private bool fromExportedNamespace(ref const ecrs.context.Context store, ecrs.registry.EntityId first, ecrs.registry.EntityId second) {
	if (const proxy = ecrs.context.findComponent!(doir.core.components.semantics.ImportProxy)(store, first))
		if (proxy.fromExportedNamespace) return true;
	if (const proxy = ecrs.context.findComponent!(doir.core.components.semantics.ImportProxy)(store, second))
		if (proxy.fromExportedNamespace) return true;
	return false;
}

// Resolves a synthetic import proxy to its underlying declaration entity so clash diagnostics carry a source span.
private ecrs.registry.EntityId clashLocation(ref const ecrs.context.Context store, ecrs.registry.EntityId entity) {
	if (const proxy = ecrs.context.findComponent!(doir.core.components.semantics.ImportProxy)(store, entity))
		return proxy.source;
	return entity;
}

// Reports `later` as a second declaration of a name `earlier` declares; `merged` names the namespace both are in when they meet through a merge.
private void reportClash(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId earlier, ecrs.registry.EntityId later, ecrs.registry.EntityId merged) {
	fp.string.String message;
	scope(exit) fp.string.free(message);
	const spelled = evaluation.strings is null ? "this name" : doir.core.strings.text(*evaluation.strings, nameOf(*evaluation.store, later));
	// A body's declarations are its bindings, each bound exactly once (SSA).
	auto parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*evaluation.store, later);
	auto type = parent is null ? null : ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, parent.parent);
	immutable inBody = type !is null && isFunctionType(*evaluation.store, type.type) && ecrs.context.hasComponent!(doir.core.components.ast.Block)(*evaluation.store, parent.parent);
	immutable exportedNs = fromExportedNamespace(*evaluation.store, earlier, later);
	const mergedSuffix = exportedNs ? "` is declared twice in one namespace, whose declarations merge (R-Merge, I-ExportNS)" : "` is declared twice in one namespace, whose declarations merge (R-Merge)";
	immutable built = fp.string.concatenate(message, "WF-Unique: `") && fp.string.concatenate(message, spelled)
		&& fp.string.concatenate(message, merged == ecrs.registry.invalidEntity ? "` is declared twice in one block" : mergedSuffix)
		&& (!inBody || fp.string.concatenate(message, "; a binding is bound exactly once, never reassigned (SSA)"));
	immutable earlierAt = clashLocation(*evaluation.store, earlier);
	immutable laterAt = clashLocation(*evaluation.store, later);
	immutable doir.core.diagnostics.Related[1] first = [doir.core.diagnostics.Related([earlierAt], "it is first declared here")];
	if (!built) {
		evaluation.refused = true;
		return;
	}
	cast(void) doir.core.evaluation.report(evaluation, laterAt, diagnose.Kind.error, fp.string.slice(message), merged == ecrs.registry.invalidEntity ? uniqueHint : mergedHint, first[]); // a refusal sets `refused`
}

// Reports every name of `index` declared twice: across non-namespaces in one block, or inside the namespaces of one name that merge.
// bounded: the nesting of merged namespaces, which `IL-Nest` bounds, through `indexOf`
private void checkUnique(ref doir.core.evaluation.Evaluation evaluation, const(ecrs.registry.EntityId)[] index, size_t depth) {
	auto store = evaluation.store;
	for (size_t i = 0; i < index.length;) {
		size_t j = i + 1;
		while (j < index.length && nameOf(*store, index[j]) == nameOf(*store, index[i])) ++j;
		bool allNamespaces = true;
		foreach (entity; index[i .. j]) allNamespaces &= isNamespace(*store, entity);
		if (!allNamespaces) {
			foreach (entity; index[i + 1 .. j])
				if (!sameImportedTarget(*store, index[i], entity)) reportClash(evaluation, index[i], entity, ecrs.registry.invalidEntity);
		}
		else if (j - i > 1) checkMerged(evaluation, index[i .. j], depth);
		i = j;
	}
}

// Reports a name two namespaces of `group`, which merge, both declare, once per duplicate against the first declaration.
// bounded: the nesting of merged namespaces, which `IL-Nest` bounds, through `indexOf`
private void checkMerged(ref doir.core.evaluation.Evaluation evaluation, const(ecrs.registry.EntityId)[] group, size_t depth) {
	foreach (k; 1 .. group.length) {
		auto inLater = indexOf(evaluation, group[k], depth + 1);
		foreach (entity; inLater) {
			immutable targetName = nameOf(*evaluation.store, entity);
			foreach (earlierNamespace; group[0 .. k]) {
				auto inEarlier = indexOf(evaluation, earlierNamespace, depth + 1);
				immutable at = fp.algorithms.lowerBound!((candidate, targetId) => nameOf(*evaluation.store, candidate).value < targetId.value)(inEarlier, targetName);
				if (at < inEarlier.length && nameOf(*evaluation.store, inEarlier[at]) == targetName) {
					if (!(isNamespace(*evaluation.store, inEarlier[at]) && isNamespace(*evaluation.store, entity))
						&& !sameImportedTarget(*evaluation.store, inEarlier[at], entity))
						reportClash(evaluation, inEarlier[at], entity, earlierNamespace);
					break;
				}
			}
		}
	}
}

// Builds `block`'s `NameIndex`; false on refusal, setting `refused`.
private bool buildIndex(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId block) {
	auto store = evaluation.store;
	auto entries = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, block);
	fp.dynarray.DynamicArray!Named named;
	scope(exit) fp.dynarray.free(named);
	size_t order = 0;
	if (entries !is null)
		foreach (entity; fp.dynarray.slice(entries.related)) {
			immutable name = nameOf(*store, entity);
			if (name != doir.core.strings.unnamed && !fp.dynarray.pushBack(named, Named(name, order++, entity))) {
				evaluation.refused = true;
				return false;
			}
			if (const view = ecrs.context.findComponent!(doir.core.components.semantics.ImportedView)(*store, entity)) {
				if (const viewBlock = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, view.viewRoot)) {
					foreach (projected; fp.dynarray.slice(viewBlock.related)) {
						immutable projectedName = nameOf(*store, projected);
						if (projectedName != doir.core.strings.unnamed && !fp.dynarray.pushBack(named, Named(projectedName, order++, projected))) {
							evaluation.refused = true;
							return false;
						}
					}
				}
			}
		}
	std.algorithm.sorting.sort!((ref firstEntity, ref secondEntity) => firstEntity.name.value != secondEntity.name.value ? firstEntity.name.value < secondEntity.name.value : firstEntity.index < secondEntity.index)(fp.dynarray.slice(named));
	auto index = ecrs.context.ensureComponent!(doir.core.components.semantics.NameIndex)(*store, block);
	if (index is null) {
		evaluation.refused = true;
		return false;
	}
	if (!doir.core.evaluation.wrote!(doir.core.components.semantics.NameIndex)(evaluation, block)
		|| (fp.dynarray.size(named) && !fp.dynarray.reserve(index.related, fp.dynarray.size(named)))) {
		cast(void) ecrs.context.removeComponent!(doir.core.components.semantics.NameIndex)(*store, block);
		evaluation.refused = true;
		return false;
	}
	foreach (targetId; fp.dynarray.slice(named)) cast(void) fp.dynarray.pushBack(index.related, targetId.entity); // reserved above
	return true;
}

// bounded: the nesting of merged namespaces, which `IL-Nest` bounds
/// Builds `block`'s `NameIndex` and checks duplicate declarations (`WF-Unique`, `R-Merge`) without going through `evaluation.demand.indexBlock`.
/// Returns false on allocation refusal.
///
/// Params:
///   evaluation = The evaluation state.
///   block = The block entity to index.
///   depth = Current merged-namespace nesting depth.
///
/// Returns: True if the index is present (even if `WF-Unique` reported diagnostics), false on refusal.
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
/// immutable root = doir.core.parse.parse(store, strings, positions, "a : T\n").get.root;
/// auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(buildBlockIndex(evaluation, root, 0));
/// ---
bool buildBlockIndex(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId block, size_t depth = 0) {
	assert(depth <= doir.core.limits.maxNesting + 1, "namespaces merged deeper than IL-Nest allows");
	auto store = evaluation.store;
	if (!ecrs.context.hasComponent!(doir.core.components.semantics.NameIndex)(*store, block)) {
		if (!buildIndex(evaluation, block)) return false;
		checkUnique(evaluation, fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.semantics.NameIndex)(*store, block).related), depth);
		if (evaluation.refused) {
			cast(void) ecrs.context.removeComponent!(doir.core.components.semantics.NameIndex)(*store, block);
			return false;
		}
	}
	return !evaluation.refused;
}

// bounded: the nesting of merged namespaces, which `IL-Nest` bounds
/// The named entries of `block`, sorted by name, those of one name in lexical order; built the first time it is asked, when every name declared twice is reported (`WF-Unique`, `R-Merge`).
/// Returns an empty slice for a block with no entries, or on a refused allocation, which sets `evaluation.refused`.
///
/// Params:
///   evaluation = The evaluation state.
///   block = The enclosing block entity id.
///   depth = The enclosing block nesting depth.
///
/// Returns: The computed result.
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
const(ecrs.registry.EntityId)[] indexOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId block, size_t depth = 0) {
	assert(depth <= doir.core.limits.maxNesting + 1, "namespaces merged deeper than IL-Nest allows");
	auto store = evaluation.store;
	if (evaluation.demand.indexBlock !is null) {
		if (!evaluation.demand.indexBlock(evaluation.demand.context, block, depth)) {
			evaluation.refused = true;
			return null;
		}
	} else if (!buildBlockIndex(evaluation, block, depth)) {
		return null;
	}
	const indexed = ecrs.context.findComponent!(doir.core.components.semantics.NameIndex)(*store, block);
	return indexed is null ? null : fp.dynarray.slice(indexed.related);
}

// The entries of `block` named `name`, in lexical order.
private const(ecrs.registry.EntityId)[] namedIn(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId block, doir.core.strings.StringId name) {
	auto index = indexOf(evaluation, block);
	auto store = evaluation.store;
	immutable from = fp.algorithms.lowerBound!((candidate, targetId) => nameOf(*store, candidate).value < targetId.value)(index, name);
	size_t to = from;
	while (to < index.length && nameOf(*store, index[to]) == name) ++to;
	return index[from .. to];
}


// --- aliases -----------------------------------------------------------------

/// How to fix a use of an alias to nothing (`A-Res`).
enum absentHint = "declare what the alias names, or point the alias at a declaration that exists";

// Reports at `subject` that it uses `alias_`, whose referent `target` names nothing (A-Res).
private void reportAbsent(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId subject, ecrs.registry.EntityId alias_) {
	fp.string.String message;
	scope(exit) fp.string.free(message);
	immutable target = ecrs.context.getComponent!(doir.core.components.ast.LookupAlias)(*evaluation.store, alias_).name;
	const spelled = evaluation.strings is null ? "its target" : doir.core.strings.text(*evaluation.strings, target);
	immutable optional = isOptionalFeature(spelled);
	immutable written = optional
		? fp.string.concatenate(message, "T-Optional: this uses an alias of `") && fp.string.concatenate(message, spelled) && fp.string.concatenate(message, "`, an optional feature the target does not provide")
		: fp.string.concatenate(message, "A-Res: this uses an alias of `") && fp.string.concatenate(message, spelled) && fp.string.concatenate(message, "`, which no declaration visible from the alias declares");
	if (!written) {
		evaluation.refused = true;
		return;
	}
	immutable doir.core.diagnostics.Related[1] at = [doir.core.diagnostics.Related([alias_], "the alias is declared here, naming what does not exist")];
	cast(void) doir.core.evaluation.report(evaluation, subject, diagnose.Kind.error, fp.string.slice(message), optional ? optionalHint : absentHint, subject == alias_ ? null : at[]); // a refusal sets `refused`
}

/// How to fix a use of an optional feature the target lacks (`T-Optional`).
enum optionalHint = "ask first with std.numbers.integer_available or float_available and put the use in the branch that runs when it is there, or build for a target that provides it";

/// The machine names a target may leave out (`T-Optional`): `opt(std)`, every width but those `T-Sig` requires.
static immutable string[9] optionalFeatures = ["machine.u16", "machine.u32", "machine.u64", "machine.i8", "machine.i16", "machine.i32", "machine.i64", "machine.f32", "machine.f64"];

// Whether `path` names an optional machine feature (T-Optional).
private bool isOptionalFeature(const(char)[] path) {
	foreach (feature; optionalFeatures)
		if (path == feature) return true;
	return false;
}

// bounded: `IL-Chain`, through `doir.core.evaluation.begin`
/// What `e` stands for once every alias on the way is followed (`A-Res`, `A-Transparent`): `e` itself unless it is an alias.
/// An alias is resolved the first time it is used, from where it is declared; one whose referent does not exist is reported at `subject`, the use, and one whose chain returns to itself is a `Q-Cycle`.
/// The entities read go into `log` unless it is null.
/// Returns `Outcome.failed` for those, already reported, and on a refused allocation, which sets `evaluation.refused`.
///
/// Params:
///   evaluation = The evaluation state.
///   entity = The target entity id.
///   subject = The primary subject entity id.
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
/// immutable entity = ecrs.context.addEntity(store);
/// assert(alpha(evaluation, entity, entity, null).entity == entity);
/// ---
Found alpha(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity, ecrs.registry.EntityId subject, doir.core.evaluation.ReadLog* log) {
	auto store = evaluation.store;
	if (!ecrs.context.hasComponent!(doir.core.components.ast.LookupAlias)(*store, entity)) {
		auto direct = ecrs.context.findComponent!(doir.core.components.ast.Alias)(*store, entity);
		return direct is null ? found(entity) : alpha(evaluation, direct.target, subject, log);
	}
	final switch (doir.core.evaluation.begin(evaluation, entity, doir.core.evaluation.Question.resolution)) {
		case doir.core.evaluation.Begun.answered: return alpha(evaluation, ecrs.context.getComponent!(doir.core.components.ast.Alias)(*store, entity).target, subject, log);
		case doir.core.evaluation.Begun.failed: return Found([ecrs.registry.invalidEntity], Outcome.failed);
		case doir.core.evaluation.Begun.started: break;
	}
	auto target = lookup(evaluation, entity, ecrs.context.getComponent!(doir.core.components.ast.LookupAlias)(*store, entity).name, log);
	if (target.outcome == Outcome.missing) reportAbsent(evaluation, subject, entity);
	Found result = target.outcome == Outcome.found ? Found([ecrs.registry.invalidEntity], Outcome.found) : Found([ecrs.registry.invalidEntity], target.outcome == Outcome.missing ? Outcome.failed : target.outcome);
	if (target.outcome == Outcome.found) {
		if (!ecrs.context.setComponent!(doir.core.components.ast.Alias)(*store, entity, doir.core.components.ast.Alias([target.entity])) || !doir.core.evaluation.wrote!(doir.core.components.ast.Alias)(evaluation, entity)) {
			evaluation.refused = true;
			result = Found([ecrs.registry.invalidEntity], Outcome.failed);
		} else result = alpha(evaluation, target.entity, subject, log);
	}
	doir.core.evaluation.end(evaluation, entity, doir.core.evaluation.Question.resolution, result.outcome == Outcome.found ? doir.core.evaluation.Answer.answered : doir.core.evaluation.Answer.failed);
	return result;
}


// --- lookup ------------------------------------------------------------------

// The parameter of function type `functionType` named `name`, or invalid.
private ecrs.registry.EntityId parameterNamed(ref const ecrs.context.Context store, ecrs.registry.EntityId functionType, doir.core.strings.StringId name) {
	foreach (parentEntity; fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(store, functionType).related))
		if (nameOf(store, parentEntity) == name) return parentEntity;
	return ecrs.registry.invalidEntity;
}

// Enclosing function type of `f` for parameter visibility (R-Param); invalid if not a function (reports nothing).
// bounded: `IL-Chain`, through `alpha`
private ecrs.registry.EntityId functionTypeOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId fixture, doir.core.evaluation.ReadLog* log) {
	auto store = evaluation.store;
	if (!ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, fixture)) return ecrs.registry.invalidEntity;
	Found type = Found([ecrs.registry.invalidEntity], Outcome.missing);
	if (auto written = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, fixture)) type = found(written.type);
	else if (auto named = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(*store, fixture)) type = lookup(evaluation, fixture, named.name, log);
	if (type.outcome == Outcome.found) type = alpha(evaluation, type.entity, fixture, log);
	immutable isFunction = type.outcome == Outcome.found && isFunctionType(*store, type.entity);
	return isFunction ? type.entity : ecrs.registry.invalidEntity;
}

// Evaluates any unexecuted `std.import(...)` calls in blocks enclosing `from` (`R-Order`); returns true if any ran and attached an `ImportedView`.
private bool demandBlockImports(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId from) {
	auto store = evaluation.store;
	immutable importName = doir.core.evaluation.stdImportStringId(evaluation);
	if (importName == doir.core.strings.unnamed) return false;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) candidates;
	scope(exit) fp.dynarray.free(candidates);
	ecrs.registry.EntityId at = from;
	foreach (climb; 0 .. doir.core.locations.maxClimb) {
		if (auto block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, at)) {
			foreach (entity; fp.dynarray.slice(block.related)) {
				if (entity == from || ecrs.context.hasComponent!(doir.core.components.semantics.ImportedView)(*store, entity)) continue;
				if (doir.core.evaluation.stateOf(evaluation, entity, doir.core.evaluation.Question.value) != doir.core.evaluation.State.unasked) continue;
				if (auto call = ecrs.context.findComponent!(doir.core.components.ast.LookupCall)(*store, entity))
					if (call.name == importName) cast(void) fp.dynarray.pushBack(candidates, entity);
			}
		}
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, at);
		if (parent is null) break;
		at = parent.parent;
	}
	bool loadedAny = false;
	foreach (candidate; fp.dynarray.slice(candidates)) {
		doir.core.types.demand(evaluation, candidate);
		if (ecrs.context.hasComponent!(doir.core.components.semantics.ImportedView)(*store, candidate)) loadedAny = true;
	}
	return loadedAny;
}

// Entry named `name` in block `at` or its merged sibling namespaces (R-Merge); invalid if none.
private ecrs.registry.EntityId mergedEntry(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId at, doir.core.strings.StringId name) {
	auto store = evaluation.store;
	if (!ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, at)) return ecrs.registry.invalidEntity;
	auto named = namedIn(evaluation, at, name);
	if (named.length) return named[0];
	auto parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, at);
	if (!isNamespace(*store, at) || parent is null || nameOf(*store, at) == doir.core.strings.unnamed) return ecrs.registry.invalidEntity;
	foreach (other; namedIn(evaluation, parent.parent, nameOf(*store, at)))
		if (other != at && isNamespace(*store, other) && ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, other)) {
			auto inOther = namedIn(evaluation, other, name);
			if (inOther.length) return inOther[0];
		}
	return ecrs.registry.invalidEntity;
}

// Searches `from`'s enclosing blocks and lower levels for `name` without triggering new imports.
private Found searchFirst(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId from, doir.core.strings.StringId name, doir.core.evaluation.ReadLog* log) {
	auto store = evaluation.store;
	ecrs.registry.EntityId child = from, at = from;
	foreach (climb; 0 .. doir.core.locations.maxClimb) {
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, at);
		if (parent is null) break;
		at = parent.parent;
		// A function type written in place sits outside the body of the declaration it types.
		const type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, at);
		immutable part = type !is null && type.type == child;
		if (!part) {
			immutable inMerged = mergedEntry(evaluation, at, name);
			if (inMerged != ecrs.registry.invalidEntity) return found(inMerged);
			if (isFunctionType(*store, at)) {
				immutable parentEntity = parameterNamed(*store, at, name);
				if (parentEntity != ecrs.registry.invalidEntity) return found(parentEntity);
			}
			immutable functionType = isFunctionType(*store, at) ? ecrs.registry.invalidEntity : functionTypeOf(evaluation, at, log);
			if (functionType != ecrs.registry.invalidEntity) {
				immutable parentEntity = parameterNamed(*store, functionType, name);
				if (parentEntity != ecrs.registry.invalidEntity) return found(parentEntity);
			}
		}
		child = at;
	}
	immutable level = doir.core.evaluation.levelOf(evaluation, at);
	auto levels = fp.dynarray.slice(evaluation.levels);
	foreach (j; (level == fp.pointer.notFound ? 0 : level + 1) .. levels.length) {
		if (level != fp.pointer.notFound && !doir.core.evaluation.sees(evaluation, level, j)) continue;
		foreach (entity; namedIn(evaluation, levels[j], name)) {
			if (j + 1 == levels.length) return found(entity);
			// A lower level's root is seen only through its namespaces (R-Unqual).
			auto through = alpha(evaluation, entity, from, log);
			if (through.outcome == Outcome.found && isNamespace(*store, through.entity)) return found(entity);
		}
	}
	return Found([ecrs.registry.invalidEntity], Outcome.missing);
}

// First declaration named `name` on `from`'s scope chain or lower levels, demanding imports on miss (`R-Order`).
private Found lookupFirst(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId from, doir.core.strings.StringId name, doir.core.evaluation.ReadLog* log) {
	immutable firstTry = searchFirst(evaluation, from, name, log);
	if (firstTry.outcome != Outcome.missing) return firstTry;
	if (demandBlockImports(evaluation, from)) return searchFirst(evaluation, from, name, log);
	return firstTry;
}

// How many namespaces one merged namespace may be written as (R-Merge); more are not searched.
private enum size_t maxMerged = 256;

// `entity` and every namespace it merges with (R-Merge), including those of its name in any block its parent merges with: `std.integer` in two `std` blocks.
// bounded: maxMerged entries, and the nesting of namespaces, each step one block outward
private const(ecrs.registry.EntityId)[] mergedGroup(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity, ref ecrs.registry.EntityId[maxMerged] buffer) {
	auto store = evaluation.store;
	auto parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, entity);
	immutable name = nameOf(*store, entity);
	buffer[0] = entity;
	if (!isNamespace(*store, entity) || parent is null || name == doir.core.strings.unnamed) return buffer[0 .. 1];
	ecrs.registry.EntityId[maxMerged] parents;
	size_t count = 0;
	foreach (block; mergedGroup(evaluation, parent.parent, parents))
		foreach (candidate; namedIn(evaluation, block, name))
			if (count < buffer.length && isNamespace(*store, candidate)) buffer[count++] = candidate;
	if (count == 0) buffer[count++] = entity;
	return buffer[0 .. count];
}

// Member named `name` of `e`: searches merged namespaces of `e`'s name (R-Merge) or `e`'s target (R-Qual).
private Found member(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity, ecrs.registry.EntityId from, doir.core.strings.StringId name, doir.core.evaluation.ReadLog* log) {
	auto store = evaluation.store;
	ecrs.registry.EntityId[maxMerged] buffer;
	foreach (groupEntry; mergedGroup(evaluation, entity, buffer)) {
		auto through = alpha(evaluation, groupEntry, from, log);
		if (through.outcome != Outcome.found) return through;
		auto named = namedIn(evaluation, through.entity, name);
		if (named.length) return found(named[0]);
		if (isFunctionType(*store, through.entity)) {
			immutable parentEntity = parameterNamed(*store, through.entity, name);
			if (parentEntity != ecrs.registry.invalidEntity) return found(parentEntity);
		}
	}
	return Found([ecrs.registry.invalidEntity], Outcome.missing);
}

// Whether `site` belongs to an infrastructure level below level 0 (`std`, target backends, or `builtin`), whose internal `machine.*` reads do not taint user libraries.
private bool isInsideLowerInfrastructure(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site) {
	if (site == ecrs.registry.invalidEntity) return false;
	auto store = evaluation.store;
	ecrs.registry.EntityId at = site;
	foreach (climb; 0 .. doir.core.locations.maxClimb) {
		immutable level = doir.core.evaluation.levelOf(evaluation, at);
		if (level != fp.pointer.notFound) return level > 0;
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, at);
		if (parent is null) break;
		at = parent.parent;
	}
	return false;
}

// Records target-specific comptime reads (`machine.*` or `-D` defines) on `evaluation` for `.bin.doir` portability tracking.
private void noteTargetSensitivity(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId resolved) {
	if (evaluation.strings is null || resolved == ecrs.registry.invalidEntity) return;
	if (isInsideLowerInfrastructure(evaluation, site)) return;
	auto store = evaluation.store;
	immutable machineId = doir.core.strings.find(*evaluation.strings, "machine");
	if (machineId != doir.core.strings.unnamed) {
		ecrs.registry.EntityId at = resolved;
		foreach (climb; 0 .. doir.core.locations.maxClimb) {
			if (nameOf(*store, at) == machineId && isNamespace(*store, at)) {
				doir.core.evaluation.recordTargetSensitivity(evaluation, doir.core.evaluation.TargetSensitivity.machineNamespace, site);
				break;
			}
			const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, at);
			if (parent is null) break;
			at = parent.parent;
		}
	}
	auto range = doir.core.locations.rootRange(*store, resolved);
	if (!range.isNull) {
		if (auto file = doir.core.evaluation.fileOf(evaluation, range.get.root)) {
			const filePath = fp.string.slice(file.path);
			if (filePath == "command line (-D)" || filePath == "<defines>")
				doir.core.evaluation.recordTargetSensitivity(evaluation, doir.core.evaluation.TargetSensitivity.commandLineDefine, site);
		}
	}
}

// bounded: `IL-Chain`, through `alpha`
/// Finds what the path `path`, written at `from`, names: its first segment on `from`'s scope chain (`R-Unqual`), each later one inside the block the one before names (`R-Qual`, `R-Merge`).
/// The result is the declaration named, not what it stands for; `alpha` follows an alias.
/// Returns `Outcome.missing` if a segment names nothing there, which the caller reports, `Outcome.pending` if an import the core does not read may declare it, and `Outcome.failed` if an alias on the way could not be followed, already reported, or an allocation was refused.
///
/// Params:
///   evaluation = The evaluation state.
///   from = The starting offset or source type.
///   path = The file path.
///   log = Optional read log for dependency tracking, or null.
///
/// Returns: The computed result.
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
/// immutable firstEntity = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, root).related[0];
/// assert(lookup(evaluation, firstEntity, doir.core.strings.intern(strings, "a.b"), null).outcome == Outcome.found);
/// assert(lookup(evaluation, firstEntity, doir.core.strings.intern(strings, "a.c"), null).outcome == Outcome.missing);
/// ---
Found lookup(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId from, doir.core.strings.StringId path, doir.core.evaluation.ReadLog* log) {
	assert(evaluation.strings !is null, "resolving names with no strings to read them by");
	const text = doir.core.strings.text(*evaluation.strings, path);
	size_t start = 0;
	Found at = Found([ecrs.registry.invalidEntity], Outcome.missing);
	foreach (segment; 0 .. doir.core.limits.maxNesting + 1) {
		size_t end = start;
		while (end < text.length && text[end] != '.') ++end;
		auto name = doir.core.strings.find(*evaluation.strings, text[start .. end]);
		if (name == doir.core.strings.unnamed) {
			if (segment == 0 && demandBlockImports(evaluation, from))
				name = doir.core.strings.find(*evaluation.strings, text[start .. end]);
			if (name == doir.core.strings.unnamed) return Found([ecrs.registry.invalidEntity], Outcome.missing);
		}
		at = segment == 0 ? lookupFirst(evaluation, from, name, log) : member(evaluation, at.entity, from, name, log);
		if (at.outcome != Outcome.found) return at;
		if (!doir.core.evaluation.read(evaluation, log, at.entity)) return Found([ecrs.registry.invalidEntity], Outcome.failed);
		if (end >= text.length) {
			noteTargetSensitivity(evaluation, from, at.entity);
			return at;
		}
		start = end + 1;
	}
	return Found([ecrs.registry.invalidEntity], Outcome.missing);
}


// --- reporting ---------------------------------------------------------------

/// How to fix a name nothing on the scope chain declares (`R-Unqual`).
enum unqualifiedHint = "declare it in this block or one enclosing it, or name it through the namespace that declares it, as in `std.u8`; a lower level's root is seen only through its namespaces";

/// How to fix a later segment its block does not declare (`R-Qual`).
enum qualifiedHint = "declare it inside the block the path leads to, or write the path that leads to it; after the first segment a path is sought only inside that block";

// Whether an enclosing function type from `from` declares parameter `name`, visible only in its body (R-Param).
private bool anotherFunctionsParameter(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId from, doir.core.strings.StringId name) {
	auto store = evaluation.store;
	ecrs.registry.EntityId at = from;
	foreach (climb; 0 .. doir.core.locations.maxClimb) {
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, at);
		if (parent is null) return false;
		at = parent.parent;
		if (auto block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, at))
			foreach (entity; fp.dynarray.slice(block.related)) {
				ecrs.registry.EntityId type = entity;
				if (!isFunctionType(*store, type))
					if (auto typeEntity = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, entity)) type = typeEntity.type;
				if (isFunctionType(*store, type) && parameterNamed(*store, type, name) != ecrs.registry.invalidEntity) return true;
			}
	}
	return false;
}

// Whether `from` is inside a declaration of type `block`, which a call may or may not splice (C-Splice).
private bool insideBlockValue(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId from) {
	auto store = evaluation.store;
	ecrs.registry.EntityId at = from;
	foreach (climb; 0 .. doir.core.locations.maxClimb) {
		if (auto written = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(*store, at))
			if (doir.core.strings.text(*evaluation.strings, written.name) == "block") return true;
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, at);
		if (parent is null) return false;
		at = parent.parent;
	}
	return false;
}

// Direct child named `name` inside `block`, or invalid if none.
private ecrs.registry.EntityId directChildNamed(ref const ecrs.context.Context store, ecrs.registry.EntityId block, doir.core.strings.StringId name) {
	const entries = ecrs.context.findComponent!(doir.core.components.ast.Block)(store, block);
	if (entries is null) return ecrs.registry.invalidEntity;
	foreach (entry; fp.dynarray.slice(entries.related))
		if (nameOf(store, entry) == name) return entry;
	return ecrs.registry.invalidEntity;
}

// Finds an unexported declaration named `name` in any imported file in `from`'s enclosing blocks (`I-Export`).
private ecrs.registry.EntityId hiddenImportedUnqualified(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId from, doir.core.strings.StringId name) {
	auto store = evaluation.store;
	ecrs.registry.EntityId at = from;
	foreach (climb; 0 .. doir.core.locations.maxClimb) {
		if (const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, at)) {
			foreach (entry; fp.dynarray.slice(block.related)) {
				const view = ecrs.context.findComponent!(doir.core.components.semantics.ImportedView)(*store, entry);
				if (view is null) continue;
				immutable hidden = directChildNamed(*store, view.importedRoot, name);
				if (hidden != ecrs.registry.invalidEntity) return hidden;
			}
		}
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, at);
		if (parent is null) break;
		at = parent.parent;
	}
	return ecrs.registry.invalidEntity;
}

// Reports `I-Export` or `I-ExportPath` when a missing name exists unexported inside an imported module; returns true if reported.
private bool reportHiddenImport(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId subject, ecrs.registry.EntityId from, const(char)[] text) {
	auto store = evaluation.store;
	size_t start = 0;
	ecrs.registry.EntityId current = ecrs.registry.invalidEntity;
	foreach (segment; 0 .. doir.core.limits.maxNesting + 1) {
		size_t end = start;
		while (end < text.length && text[end] != '.') ++end;
		const segmentText = text[start .. end];
		immutable name = doir.core.strings.find(*evaluation.strings, segmentText);
		if (name == doir.core.strings.unnamed) return false;
		if (segment == 0) {
			immutable first = searchFirst(evaluation, from, name, null);
			if (first.outcome != Outcome.found) {
				immutable hidden = hiddenImportedUnqualified(evaluation, from, name);
				if (hidden == ecrs.registry.invalidEntity) return false;
				fp.string.String message;
				scope(exit) fp.string.free(message);
				if (!fp.string.append(message, "I-Export: `", segmentText, "` is declared in an imported file, but not exported")) {
					evaluation.refused = true;
					return true;
				}
				immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([hidden], "declared here without `export`")];
				cast(void) doir.core.evaluation.report(evaluation, subject, diagnose.Kind.error, fp.string.slice(message), "mark the declaration `export` in the imported file if importers should see it", related[]);
				return true;
			}
			current = first.entity;
		} else {
			immutable next = member(evaluation, current, from, name, null);
			if (next.outcome != Outcome.found) {
				ecrs.registry.EntityId[maxMerged] buffer;
				foreach (groupEntry; mergedGroup(evaluation, current, buffer)) {
					const proxy = ecrs.context.findComponent!(doir.core.components.semantics.ImportProxy)(*store, groupEntry);
					if (proxy is null) continue;
					immutable hidden = directChildNamed(*store, proxy.source, name);
					if (hidden == ecrs.registry.invalidEntity) continue;
					fp.string.String message;
					scope(exit) fp.string.free(message);
					if (!fp.string.append(message, "I-ExportPath: `", segmentText, "` is declared inside imported namespace `", text[0 .. start - 1], "`, but not exported")) {
						evaluation.refused = true;
						return true;
					}
					immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([hidden], "declared here without `export`")];
					cast(void) doir.core.evaluation.report(evaluation, subject, diagnose.Kind.error, fp.string.slice(message), "mark the member or its enclosing namespace `export` in the imported file", related[]);
					return true;
				}
				return false;
			}
			current = next.entity;
		}
		if (end >= text.length) return false;
		start = end + 1;
	}
	return false;
}

/// Reports at `subject` that the path `path`, written at `from`, names nothing: `R-Unqual` if its first segment is missing, noting a parameter of another function's type (`R-Param`), else `R-Qual`.
/// A refused allocation loses the report and sets `evaluation.refused`.
///
/// Params:
///   evaluation = The evaluation state.
///   subject = The primary subject entity id.
///   from = The starting offset or source type.
///   path = The file path.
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
/// assert(fp.dynarray.size(evaluation.diagnostics) == 1);
/// ---
void reportMissing(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId subject, ecrs.registry.EntityId from, doir.core.strings.StringId path) {
	const text = doir.core.strings.text(*evaluation.strings, path);
	if (reportHiddenImport(evaluation, subject, from, text)) return;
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
	fp.string.String message;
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
/// Params:
///   evaluation = The evaluation state.
///   name = The interned identifier name.
///
/// Returns: The computed result.
/// Examples:
/// ---
/// static import ecrs.registry;
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(builtinNamed(evaluation, "type") == ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId builtinNamed(ref doir.core.evaluation.Evaluation evaluation, const(char)[] name) {
	auto levels = fp.dynarray.slice(evaluation.levels);
	if (levels.length == 0 || evaluation.strings is null) return ecrs.registry.invalidEntity;
	immutable id = doir.core.strings.find(*evaluation.strings, name);
	if (id == doir.core.strings.unnamed) return ecrs.registry.invalidEntity;
	auto named = namedIn(evaluation, levels[$ - 1], id);
	return named.length ? named[0] : ecrs.registry.invalidEntity;
}

/// The declaration named `name` directly inside the builtin level's `compiler` namespace, or `invalidEntity` if absent.
///
/// Params:
///   evaluation = The evaluation state.
///   name = Declaration name inside `compiler`.
///
/// Returns: Its entity id, or `invalidEntity`.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.registry;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// assert(compilerNamed(evaluation, "label") == ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId compilerNamed(ref doir.core.evaluation.Evaluation evaluation, const(char)[] name) {
	immutable compilerNamespace = builtinNamed(evaluation, "compiler");
	if (compilerNamespace == ecrs.registry.invalidEntity || evaluation.strings is null) return ecrs.registry.invalidEntity;
	immutable id = doir.core.strings.find(*evaluation.strings, name);
	if (id == doir.core.strings.unnamed) return ecrs.registry.invalidEntity;
	auto named = namedIn(evaluation, compilerNamespace, id);
	return named.length ? named[0] : ecrs.registry.invalidEntity;
}

/// How to fix `std.types.self` outside a type definition (`TF-Self`).
enum selfHint = "use std.types.self only inside a type definition's braces, where it names that type, as in `next : self_pointer` with `self_pointer : type = std.types.pointer(std.types.self)`";

// Whether `e` is std's `self`, the bodyless `types.self : type` that TF-Self resolves in place.
private bool isSelf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity) {
	auto store = evaluation.store;
	if (evaluation.strings is null || nameOf(*store, entity) != doir.core.evaluation.selfStringId(evaluation) || ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, entity)) return false;
	auto parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, entity);
	if (parent is null || nameOf(*store, parent.parent) != doir.core.strings.find(*evaluation.strings, "types")) return false;
	auto above = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, parent.parent);
	return above !is null && nameOf(*store, above.parent) == doir.core.strings.find(*evaluation.strings, "std");
}

// The type definition enclosing `from`, which `std.types.self` names there (TF-Self); invalid if none does.
private ecrs.registry.EntityId enclosingType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId from) {
	auto store = evaluation.store;
	ecrs.registry.EntityId at = from;
	foreach (climb; 0 .. doir.core.locations.maxClimb) {
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, at);
		if (parent is null) return ecrs.registry.invalidEntity;
		at = parent.parent;
		if (ecrs.context.hasComponent!(doir.core.components.ast.TypeDefinition)(*store, at) && ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, at) && !isFunctionType(*store, at)) return at;
	}
	return ecrs.registry.invalidEntity;
}

// Resolves path `name` at `from`, reporting misses at `subject`; std's `self` names the enclosing type (TF-Self).
private Found resolveName(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId from, ecrs.registry.EntityId subject, doir.core.strings.StringId name, doir.core.evaluation.ReadLog* log) {
	auto named = lookup(evaluation, from, name, log);
	if (named.outcome == Outcome.missing) {
		reportMissing(evaluation, subject, from, name);
		return Found([ecrs.registry.invalidEntity], Outcome.failed);
	}
	if (named.outcome != Outcome.found) return named;
	auto target = alpha(evaluation, named.entity, subject, log);
	if (target.outcome != Outcome.found || !isSelf(evaluation, target.entity)) return target;
	immutable defined = enclosingType(evaluation, from);
	if (defined != ecrs.registry.invalidEntity) return found(defined);
	cast(void) doir.core.evaluation.report(evaluation, subject, diagnose.Kind.error, "TF-Self: std.types.self names the type being defined, and no type definition encloses this", selfHint); // a refusal sets `refused`
	return Found([ecrs.registry.invalidEntity], Outcome.failed);
}

// bounded: `IL-Chain`, through `alpha`
/// The type `e` is declared with, resolved and followed through aliases (`A-Res`), and written as its `TypeOf`: `pending` for `_`, which deduction decides (`D-Return`), and the builtin `deduced_type` for `deduced type`.
/// Returns what `resolveName` does for a type that names nothing, reported at `subject`.
///
/// Params:
///   evaluation = The evaluation state.
///   entity = The target entity id.
///   subject = The primary subject entity id.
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
/// immutable entity = ecrs.context.addEntity(store);
/// assert(resolveType(evaluation, entity, entity, null).outcome == Outcome.missing);
/// ---
Found resolveType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity, ecrs.registry.EntityId subject, doir.core.evaluation.ReadLog* log) {
	auto store = evaluation.store;
	if (auto type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, entity)) return alpha(evaluation, type.type, subject, log);
	auto written = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(*store, entity);
	if (written is null) return Found([ecrs.registry.invalidEntity], Outcome.missing);
	const text = doir.core.strings.text(*evaluation.strings, written.name);
	if (text == "_") return Found([ecrs.registry.invalidEntity], Outcome.pending);
	Found type = text == doir.core.components.ast.deducedTypeName ? found(builtinNamed(evaluation, "deduced_type")) : resolveName(evaluation, entity, subject, written.name, log);
	if (type.outcome == Outcome.found && type.entity == ecrs.registry.invalidEntity) return Found([ecrs.registry.invalidEntity], Outcome.missing);
	if (type.outcome == Outcome.found && (!ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(*store, entity, doir.core.components.ast.TypeOf([type.entity])) || !doir.core.evaluation.wroteWhen!(doir.core.components.ast.TypeOf, doir.core.components.ast.LookupTypeOf)(evaluation, entity))) {
		evaluation.refused = true;
		return Found([ecrs.registry.invalidEntity], Outcome.failed);
	}
	return type;
}

// Resolves the parameters' types and the return type of function type `f`; false if one names nothing, reported.
private bool resolveFunctionType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId fixture, doir.core.evaluation.ReadLog* log) {
	auto store = evaluation.store;
	bool resolved = true;
	auto parameters = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(*store, fixture).related);
	foreach (parentEntity; parameters)
		resolved = resolveType(evaluation, parentEntity, parentEntity, log).outcome != Outcome.failed && resolved;
	// Only a run of trailing parameters may have defaults, so a call omits a suffix of them (F-Default).
	ecrs.registry.EntityId defaulted = ecrs.registry.invalidEntity;
	foreach (parentEntity; parameters) {
		immutable has = ecrs.context.hasComponent!(doir.core.components.ast.ConstantVal)(*store, parentEntity) || ecrs.context.hasComponent!(doir.core.components.ast.LookupValue)(*store, parentEntity);
		if (has) defaulted = parentEntity;
		else if (defaulted != ecrs.registry.invalidEntity) {
			immutable doir.core.diagnostics.Related[1] earlier = [doir.core.diagnostics.Related([defaulted], "this parameter has a default, and one without follows it")];
			cast(void) doir.core.evaluation.report(evaluation, parentEntity, diagnose.Kind.error, "F-Default: only a run of trailing parameters may have defaults, and this one follows a parameter that has one", "give this parameter a default too, or move the defaulted parameters after it", earlier[]); // a refusal sets `refused`
			resolved = false;
			break;
		}
	}
	auto returned = ecrs.context.findComponent!(doir.core.components.ast.LookupFunctionReturn)(*store, fixture);
	if (returned is null || ecrs.context.hasComponent!(doir.core.components.ast.FunctionReturn)(*store, fixture) || doir.core.strings.text(*evaluation.strings, returned.name) == "_") return resolved;
	immutable name = returned.name;
	// A parameter named in the function type's own return type is that parameter (R-Param).
	immutable own = parameterNamed(*store, fixture, name);
	auto type = own != ecrs.registry.invalidEntity ? found(own) : resolveName(evaluation, fixture, fixture, name, log);
	if (type.outcome != Outcome.found) return resolved && type.outcome != Outcome.failed;
	if (ecrs.context.setComponent!(doir.core.components.ast.FunctionReturn)(*store, fixture, doir.core.components.ast.FunctionReturn([type.entity])) && doir.core.evaluation.wroteWhen!(doir.core.components.ast.FunctionReturn, doir.core.components.ast.LookupFunctionReturn)(evaluation, fixture)) return resolved;
	evaluation.refused = true;
	return false;
}

// Resolves the callee and arguments of call `e` (WF-Arg); false if one names nothing, reported.
private bool resolveCall(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity, doir.core.evaluation.ReadLog* log) {
	auto store = evaluation.store;
	auto callee = resolveName(evaluation, entity, entity, ecrs.context.getComponent!(doir.core.components.ast.LookupCall)(*store, entity).name, log);
	bool resolved = callee.outcome != Outcome.failed;
	bool allFound = callee.outcome == Outcome.found;
	auto inputs = doir.core.components.ast.FunctionInputs();
	bool owned = true;
	scope(exit) if (owned) inputs.finalize();
	if (auto written = ecrs.context.findComponent!(doir.core.components.ast.LookupFunctionInputs)(*store, entity))
		foreach (name; fp.dynarray.slice(written.names)) {
			auto argument = resolveName(evaluation, entity, entity, name, log);
			resolved = argument.outcome != Outcome.failed && resolved;
			if (argument.outcome != Outcome.found) {
				allFound = false;
				continue;
			}
			if (!fp.dynarray.pushBack(inputs.related, argument.entity)) {
				evaluation.refused = true;
				return false;
			}
		}
	if (!resolved || !allFound || ecrs.context.hasComponent!(doir.core.components.ast.TypeDefinition)(*store, entity)) {
		if (resolved && !allFound && !ecrs.context.hasComponent!(doir.core.components.ast.TypeDefinition)(*store, entity))
			doir.core.evaluation.pending(evaluation, entity, "a call names something an import may declare");
		return resolved;
	}
	if (ecrs.context.setComponent!(doir.core.components.ast.Call)(*store, entity, doir.core.components.ast.Call([callee.entity])) && ecrs.context.setComponent!(doir.core.components.ast.FunctionInputs)(*store, entity, inputs)
		&& doir.core.evaluation.wrote!(doir.core.components.ast.Call)(evaluation, entity) && doir.core.evaluation.wroteWhen!(doir.core.components.ast.FunctionInputs, doir.core.components.ast.LookupCall)(evaluation, entity)) {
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
/// Params:
///   evaluation = The evaluation state.
///   declaration = The declaration entity id.
///   log = Optional read log for dependency tracking, or null.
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
/// assert(resolveDeclaration(evaluation, ecrs.context.addEntity(store), null));
/// ---
bool resolveDeclaration(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId declaration, doir.core.evaluation.ReadLog* log) {
	auto store = evaluation.store;
	if (auto parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, declaration)) cast(void) indexOf(evaluation, parent.parent); // a refusal sets `refused`
	bool resolved = resolveType(evaluation, declaration, declaration, log).outcome != Outcome.failed;
	if (isFunctionType(*store, declaration)) resolved = resolveFunctionType(evaluation, declaration, log) && resolved;
	if (auto type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, declaration)) {
		const part = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, type.type);
		if (part !is null && part.parent == declaration && isFunctionType(*store, type.type)) resolved = resolveFunctionType(evaluation, type.type, log) && resolved;
	}
	if (ecrs.context.hasComponent!(doir.core.components.ast.LookupCall)(*store, declaration) && !ecrs.context.hasComponent!(doir.core.components.ast.Call)(*store, declaration)) resolved = resolveCall(evaluation, declaration, log) && resolved;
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
		ecrs.registry.EntityId root;
	}

	private void setUp(ref Fixture fixture, const(char)[] text, const(string)[] lower = null) {
		fixture.store = ecrs.context.create();
		fixture.evaluation = doir.core.evaluation.Evaluation(&fixture.store, &fixture.strings, &fixture.positions);
		fixture.root = doir.core.parse.parse(fixture.store, fixture.strings, fixture.positions, text).get.root;
		assert(doir.core.evaluation.addLevel(fixture.evaluation, fixture.root), "doir.core.evaluation.addLevel(f.evaluation, f.root)");

		foreach (levelText; lower) assert(doir.core.evaluation.addLevel(fixture.evaluation, doir.core.parse.parse(fixture.store, fixture.strings, fixture.positions, levelText).get.root), "add lower level");
	}

	private void tearDown(ref Fixture fixture) {
		doir.core.evaluation.free(fixture.evaluation);
		doir.core.positions.free(fixture.positions);
		doir.core.strings.free(fixture.strings);
		ecrs.context.free(fixture.store);
	}

	// The entry of `block` at `path` of indices, each into the block the one before names.
	private ecrs.registry.EntityId at(ref Fixture fixture, ecrs.registry.EntityId block, scope const(size_t)[] path...) {
		foreach (i; path) block = ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, block).related[i];
		return block;
	}

	private ecrs.registry.EntityId typeOf(ref Fixture fixture, ecrs.registry.EntityId entity) {
		auto type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(fixture.store, entity);
		return type is null ? ecrs.registry.invalidEntity : type.type;
	}
}

@system unittest { // scopes: shadowing, forward references, parameters, merged namespaces and the levels below
	static immutable string[2] lowerLevels = ["hidden : type = {}\nlibrary : namespace = {}\n", "low_t : type = {}\ntype : type = {}\nnamespace : type = {}\n"];
	Fixture fixture;
	setUp(fixture, "x : T\nT : type = {}\nns : namespace = {\n\tT : type = {}\n\ty : T\n\tz : other.U\n}\nf : (P: type, a: P) -> P = {\n\tb : P\n}\nns : namespace = {\n\tw : T\n}\nother : namespace = {\n\tU : type = {}\n}\nlow : low_t\n",
		lowerLevels[]);
	scope(exit) tearDown(fixture);
	immutable T = at(fixture, fixture.root, 1), innerT = at(fixture, fixture.root, 2, 0), U = at(fixture, fixture.root, 5, 0);
	static immutable size_t[][7] declarations = [[0], [2, 1], [2, 2], [3], [3, 0], [4, 0], [6]];
	foreach (path; declarations) assert(resolveDeclaration(fixture.evaluation, at(fixture, fixture.root, path), null), "declaration resolves");
	assert(typeOf(fixture, at(fixture, fixture.root, 0)) == T, "a forward reference resolves (R-Order)");
	assert(typeOf(fixture, at(fixture, fixture.root, 2, 1)) == innerT, "an inner name shadows an outer one (R-Shadow)");
	assert(typeOf(fixture, at(fixture, fixture.root, 2, 2)) == U, "a path's later segments are sought inside its first (R-Qual)");
	immutable fType = typeOf(fixture, at(fixture, fixture.root, 3));
	immutable P = ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(fixture.store, fType).related[0];
	assert(typeOf(fixture, at(fixture, fixture.root, 3, 0)) == P, "a body sees its function's parameters (R-Param)");
	assert(ecrs.context.getComponent!(doir.core.components.ast.FunctionReturn)(fixture.store, fType).type == P, "the return type names a parameter");
	assert(typeOf(fixture, at(fixture, fixture.root, 4, 0)) == innerT, "namespaces of one name merge, so the first block's `T` is seen from the second (R-Merge)");
	assert(typeOf(fixture, at(fixture, fixture.root, 6)) != ecrs.registry.invalidEntity, "the builtin block, the lowest level, is seen whole");
	assert(fp.dynarray.size(fixture.evaluation.diagnostics) == 0, "fp.dynarray.size(f.evaluation.diagnostics) == 0");


	// A lower level's root is seen only through its namespaces (R-Unqual).
	immutable library = doir.core.strings.intern(fixture.strings, "library"), hidden = doir.core.strings.intern(fixture.strings, "hidden");
	assert(lookup(fixture.evaluation, fixture.root, library, null).outcome == Outcome.found, "lookup(f.evaluation, f.root, library, null).outcome == Outcom...");

	assert(lookup(fixture.evaluation, fixture.root, hidden, null).outcome == Outcome.missing, "lookup(f.evaluation, f.root, hidden, null).outcome == Outcome...");

}

@system unittest { // aliases: followed where used, missing referents reported at the use, and chains back to themselves a Q-Cycle
	Fixture fixture;
	setUp(fixture, "a : alias = b\nb : alias = a\ngood : alias = target\ntarget : type = {}\nmissing : alias = nowhere\nuse : good\nbad : missing\nloop : a\n");
	scope(exit) tearDown(fixture);
	immutable target = at(fixture, fixture.root, 3);
	assert(resolveDeclaration(fixture.evaluation, at(fixture, fixture.root, 5), null), "a use reads through the alias (A-Transparent)");
	assert(typeOf(fixture, at(fixture, fixture.root, 5)) == target, "a use reads through the alias (A-Transparent)");

	assert(fp.dynarray.size(fixture.evaluation.diagnostics) == 0, "an alias to nothing is no error until used (A-Res)");
	assert(!resolveDeclaration(fixture.evaluation, at(fixture, fixture.root, 6), null), "!resolveDeclaration(f.evaluation, at(f, f.root, 6), null)");

	auto absent = fixture.evaluation.diagnostics[0];
	assert(fp.string.startsWith(fp.string.slice(absent.message), "A-Res: "), "fp.string.startsWith(fp.string.slice(absent.message), \"A-Res...");
	assert(fp.string.slice(absent.hint) == absentHint, "fp.string.slice(absent.hint) == absentHint");

	assert(absent.subject == at(fixture, fixture.root, 6), "absent.subject == at(f, f.root, 6)");
	assert(absent.annotations[0].target == at(fixture, fixture.root, 4), "absent.annotations[0].target == at(f, f.root, 4)");

	assert(!resolveDeclaration(fixture.evaluation, at(fixture, fixture.root, 7), null), "!resolveDeclaration(f.evaluation, at(f, f.root, 7), null)");

	assert(fp.string.startsWith(fp.string.slice(fixture.evaluation.diagnostics[1].message), "Q-Cycle: the resolution of `a` needs the resolution of `b`"), "fp.string.startsWith(fp.string.slice(f.evaluation.diagnostics...");

	assert(fp.dynarray.size(fixture.evaluation.diagnostics) == 2, "a cycle is reported once");
	assert(!resolveDeclaration(fixture.evaluation, at(fixture, fixture.root, 7), null), "a cycle is reported once");
	assert(fp.dynarray.size(fixture.evaluation.diagnostics) == 2, "a cycle is reported once");

}

@system unittest { // a namespace nested in merged namespaces merges too, and a level sees only the levels setBelow leaves it (R-Merge, R-Unqual, L-Tower)
	static immutable string[2] lowerLevels = ["beside : namespace = {\n\tk : type = {}\n}\n", "type : type = {}\nnamespace : type = {}\n"];
	Fixture fixture;
	setUp(fixture, "s : namespace = {\n\tinner : namespace = {\n\t\ta : type = {}\n\t}\n}\ns : namespace = {\n\tinner : namespace = {\n\t\tb : type = {}\n\t}\n}\nuse_a : s.inner.a\nuse_b : s.inner.b\nnear : beside.k\n", lowerLevels[]);
	scope(exit) tearDown(fixture);
	immutable first = at(fixture, fixture.root, 0, 0, 0), second = at(fixture, fixture.root, 1, 0, 0);
	assert(resolveDeclaration(fixture.evaluation, at(fixture, fixture.root, 2), null), "a path into the first block resolves");
	assert(typeOf(fixture, at(fixture, fixture.root, 2)) == first, "to the first block's member");
	assert(resolveDeclaration(fixture.evaluation, at(fixture, fixture.root, 3), null), "a path into the second block's nested namespace resolves");
	assert(typeOf(fixture, at(fixture, fixture.root, 3)) == second, "through the merged `inner`");
	assert(resolveDeclaration(fixture.evaluation, at(fixture, fixture.root, 4), null), "a level sees every level after it by default");

	assert(doir.core.evaluation.setBelow(fixture.evaluation, 0, 1UL << 2), "the program sees only the builtin level");
	immutable beside = doir.core.strings.intern(fixture.strings, "beside");
	assert(lookup(fixture.evaluation, fixture.root, beside, null).outcome == Outcome.missing, "a level setBelow leaves out is not searched");
}

@system unittest { // a use of an alias of an optional machine feature the target lacks is a T-Optional error at the use (T-Optional)
	Fixture fixture;
	setUp(fixture, "machine : namespace = {\n\tu8 : type = {}\n}\nf32 : alias = machine.f32\nhalf : f32\n");
	scope(exit) tearDown(fixture);
	assert(resolveDeclaration(fixture.evaluation, at(fixture, fixture.root, 1), null), "declaring the alias is well formed");
	assert(fp.dynarray.size(fixture.evaluation.diagnostics) == 0, "and reports nothing");
	assert(!resolveDeclaration(fixture.evaluation, at(fixture, fixture.root, 2), null), "using it fails");
	auto absent = fixture.evaluation.diagnostics[0];
	assert(fp.string.startsWith(fp.string.slice(absent.message), "T-Optional: this uses an alias of `machine.f32`"), "naming the optional feature");
	assert(fp.string.slice(absent.hint) == optionalHint, "with a hint to ask first");
	assert(absent.subject == at(fixture, fixture.root, 2), "at the use");
}

@system unittest { // reports: an unknown name, a missing later segment, another function's parameter, a name declared twice, merged members declared twice
	Fixture fixture;
	setUp(fixture, "x : nowhere\nns : namespace = {}\ny : ns.inside\nunary_t : type = (n: T) -> T\ng : (v: T) -> T = {\n\t_ : n\n}\nd : T\nd : T\ns : namespace = {\n\tm : T\n}\ns : namespace = {\n\tm : T\n}\nT : type = {}\n");
	scope(exit) tearDown(fixture);
	assert(!resolveDeclaration(fixture.evaluation, at(fixture, fixture.root, 0), null), "!resolveDeclaration(f.evaluation, at(f, f.root, 0), null)");

	assert(!resolveDeclaration(fixture.evaluation, at(fixture, fixture.root, 2), null), "!resolveDeclaration(f.evaluation, at(f, f.root, 2), null)");

	assert(!resolveDeclaration(fixture.evaluation, at(fixture, fixture.root, 4, 0), null), "!resolveDeclaration(f.evaluation, at(f, f.root, 4, 0), null)");

	auto diagnostics = fp.dynarray.slice(fixture.evaluation.diagnostics);
	assert(diagnostics.length == 5, "the root's index reports its two clashes when first built, before the three names");
	assert(fp.string.slice(diagnostics[0].message) == "WF-Unique: `d` is declared twice in one block", "fp.string.slice(d[0].message) == \"WF-Unique: `d` is declared...");
	assert(fp.string.slice(diagnostics[0].hint) == uniqueHint, "fp.string.slice(d[0].hint) == uniqueHint");

	assert(diagnostics[0].subject == at(fixture, fixture.root, 6), "d[0].subject == at(f, f.root, 6)");
	assert(diagnostics[0].annotations[0].target == at(fixture, fixture.root, 5), "d[0].annotations[0].target == at(f, f.root, 5)");
	assert(fp.string.slice(diagnostics[0].annotations[0].message) == "it is first declared here", "fp.string.slice(d[0].annotations[0].message) == \"it is first...");

	assert(fp.string.startsWith(fp.string.slice(diagnostics[1].message), "WF-Unique: `m` is declared twice in one namespace, whose declarations merge (R-Merge)"), "fp.string.startsWith(fp.string.slice(d[1].message), \"WF-Uniq...");
	assert(fp.string.slice(diagnostics[1].hint) == mergedHint, "fp.string.slice(d[1].hint) == mergedHint");

	assert(fp.string.slice(diagnostics[2].message) == "R-Unqual: no declaration named `nowhere` is visible here", "fp.string.slice(d[2].message) == \"R-Unqual: no declaration n...");
	assert(fp.string.slice(diagnostics[2].hint) == unqualifiedHint, "fp.string.slice(d[2].hint) == unqualifiedHint");

	assert(fp.string.startsWith(fp.string.slice(diagnostics[3].message), "R-Qual: "), "fp.string.startsWith(fp.string.slice(d[3].message), \"R-Qual:...");
	assert(fp.string.slice(diagnostics[3].hint) == qualifiedHint, "fp.string.slice(d[3].hint) == qualifiedHint");

	assert(fp.string.slice(diagnostics[4].message) == "R-Unqual: no declaration named `n` is visible here; it is a parameter of another function's type, which only that function's body sees (R-Param)", "fp.string.slice(d[4].message) == \"R-Unqual: no declaration n...");

}

@system unittest { // pastes: the declarations land in the includer's block after the paste, keyed there and located in their own file
	static import doir.core.components.source;
	static import doir.core.locations;
	static import doir.core.paste;
	static import fp.io;
	__gshared const(char)[] pastedText = "p : T = 1\nq : T = 2\n";
	static std.typecons.Nullable!(fp.string.String) readPasted(const(char)[] path) @nogc nothrow {
		assert(path == "dir/pasted.doir", "path == \"dir/pasted.doir\"");

		return fp.string.clone(pastedText);
	}
	Fixture fixture;
	setUp(fixture, "path : c = \"pasted.doir\"\n_ : T = compiler.paste_file(path)\nlast : T\n");
	scope(exit) tearDown(fixture);
	assert(doir.core.evaluation.addFile(fixture.evaluation, fixture.root, "dir/main.doir", fp.string.clone("x").get), "doir.core.evaluation.addFile(f.evaluation, f.root, \"dir/main...");

	fixture.evaluation.readFile = &readPasted;
	assert(doir.core.paste.pasteFiles(fixture.evaluation, fixture.root), "doir.core.paste.pasteFiles(f.evaluation, f.root)");
	assert(fp.dynarray.size(fixture.evaluation.diagnostics) == 0, "fp.dynarray.size(f.evaluation.diagnostics) == 0");

	auto entries = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fixture.root).related);
	assert(entries.length == 5, "entries.length == 5");
	assert(nameOf(fixture.store, entries[2]) == doir.core.strings.find(fixture.strings, "p"), "nameOf(f.store, entries[2]) == doir.core.strings.find(f.strin...");
	assert(nameOf(fixture.store, entries[3]) == doir.core.strings.find(fixture.strings, "q"), "nameOf(f.store, entries[3]) == doir.core.strings.find(f.strin...");

	assert(ecrs.context.getComponent!(doir.core.components.ast.Parent)(fixture.store, entries[2]).parent == fixture.root, "ecrs.context.getComponent!(doir.core.components.ast.Parent)(f...");

	foreach (i; 1 .. entries.length)
		assert(doir.core.positions.precedes(fixture.positions, ecrs.context.getComponent!(doir.core.components.source.LexicalPosition)(fixture.store, entries[i - 1]).at, ecrs.context.getComponent!(doir.core.components.source.LexicalPosition)(fixture.store, entries[i]).at), "pasted declarations are keyed as if written there (C-Order)");
	immutable queryPath = doir.core.locations.rootRange(fixture.store, entries[3]).get;
	assert(pastedText[queryPath.start .. queryPath.end] == "q : T = 2", "pastedText[q.start .. q.end] == \"q : T = 2\"");
	assert(fp.string.slice(doir.core.evaluation.fileOf(fixture.evaluation, queryPath.root).path) == "dir/pasted.doir", "fp.string.slice(doir.core.evaluation.fileOf(f.evaluation, q.r...");

	assert(lookup(fixture.evaluation, entries[4], doir.core.strings.find(fixture.strings, "q"), null).entity == entries[3], "pasted names are the block's own");
	assert(doir.core.paste.pasteFiles(fixture.evaluation, fixture.root), "no paste runs twice");
	assert(fp.dynarray.size(ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fixture.root).related) == 5, "no paste runs twice");

}

@system unittest { // seeded: lookups through random nested namespaces agree with a model of the scope chain (R-Unqual, R-Qual, R-Shadow)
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
			immutable parentEntity = fp.algorithms.randomBelow(random, count), targetId = fp.algorithms.randomBelow(random, names);
			if (taken[parentEntity][targetId]) continue;
			taken[parentEntity][targetId] = true;
			parent[count] = parentEntity;
			name[count] = targetId;
			++count;
		}
		// Writes node i and its children in preorder, the order the parse creates them in.
		fp.string.String text;
		scope(exit) fp.string.free(text);
		size_t[nodeCount] order;
		size_t written = 0;
		void write(size_t i, size_t depth) @nogc nothrow {
			order[written++] = i;
			if (i != 0) {
				foreach (k; 1 .. depth) assert(fp.string.concatenate(text, "\t"), "append tab");
				assert(fp.string.concatenate(text, spelled[name[i]]), "fp.string.concatenate(text, spelled[name[i]])");
				assert(fp.string.concatenate(text, " : namespace = {\n"), "fp.string.concatenate(text, \" : namespace = {\\n\")");

			}
			foreach (childIndex; 1 .. nodeCount) {
				if (parent[childIndex] == i) write(childIndex, depth + 1);
			}
			if (i != 0) {
				foreach (k; 1 .. depth) assert(fp.string.concatenate(text, "\t"), "append tab");
				assert(fp.string.concatenate(text, "}\n"), "fp.string.concatenate(text, \"}\\n\")");

			}
		}
		write(0, 0);
		Fixture fixture;
		setUp(fixture, fp.string.slice(text));
		scope(exit) tearDown(fixture);
		ecrs.registry.EntityId[nodeCount] entity;
		alias Tree = ecrs.tree.View!(doir.core.components.ast.Block, doir.core.limits.maxNesting + 1);
		size_t k = 0;
		foreach (node; fp.tree.nodes!(fp.tree.Order.preorder)(Tree(&fixture.store), fixture.root)) entity[order[k++]] = node;
		assert(k == nodeCount, "k == nodeCount");

		foreach (query; 0 .. 40) {
			immutable from = fp.algorithms.randomBelow(random, nodeCount);
			immutable first = fp.algorithms.randomBelow(random, names), second = fp.algorithms.randomBelow(random, names);
			immutable twoSegments = fp.algorithms.randomBelow(random, 2) == 1;
			// The model's first segment: the nearest enclosing block, from `from`'s own, with a child of that name.
			size_t expected = fp.pointer.notFound;
			for (size_t scope_ = from;; scope_ = parent[scope_]) {
				foreach (childIndex; 1 .. nodeCount) {
					if (parent[childIndex] == scope_ && name[childIndex] == first) expected = childIndex;
				}
				if (expected != fp.pointer.notFound || scope_ == 0) break;
			}
			if (twoSegments && expected != fp.pointer.notFound) {
				size_t inside = fp.pointer.notFound;
				foreach (childIndex; 1 .. nodeCount) {
					if (parent[childIndex] == expected && name[childIndex] == second) inside = childIndex;
				}
				expected = inside;
			}
			fp.string.String path;
			scope(exit) fp.string.free(path);
			assert(fp.string.concatenate(path, spelled[first]), "fp.string.concatenate(path, spelled[first])");
			assert((!twoSegments || (fp.string.concatenate(path, ".") && fp.string.concatenate(path, spelled[second]))), "(!twoSegments || (fp.string.concatenate(path, \".\") && fp.st...");

			// A lookup from inside node `from` starts in its block: from a declaration it contains.
			immutable within = from == 0 ? fixture.root : entity[from];
			auto inside = ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, within);
			immutable start = fp.dynarray.size(inside.related) ? inside.related[0] : ecrs.registry.invalidEntity;
			if (start == ecrs.registry.invalidEntity) continue;
			const got = lookup(fixture.evaluation, start, doir.core.strings.intern(fixture.strings, fp.string.slice(path)), null);
			if (expected == fp.pointer.notFound) assert(got.outcome == Outcome.missing, "expected missing outcome");
			else {
				assert(got.outcome == Outcome.found, "expected found outcome");
				assert(got.entity == entity[expected], "resolved entity matches model");
			}
		}
	}
}

@system unittest { // std.types.self names the enclosing type definition, and outside one is TF-Self
	Fixture fixture;
	setUp(fixture, "std : namespace = {\n\ttypes : namespace = {\n\t\tself : type\n\t}\n}\nnode : type = {\n\tnext : std.types.self\n}\nloose : std.types.self\ntype : type = {}\n");
	scope(exit) tearDown(fixture);
	immutable node = at(fixture, fixture.root, 1);
	assert(resolveDeclaration(fixture.evaluation, at(fixture, fixture.root, 1, 0), null), "resolveDeclaration(f.evaluation, at(f, f.root, 1, 0), null)");
	assert(typeOf(fixture, at(fixture, fixture.root, 1, 0)) == node, "typeOf(f, at(f, f.root, 1, 0)) == node");

	assert(!resolveDeclaration(fixture.evaluation, at(fixture, fixture.root, 2), null), "!resolveDeclaration(f.evaluation, at(f, f.root, 2), null)");

	auto diagnostics = fixture.evaluation.diagnostics[0];
	assert(fp.string.startsWith(fp.string.slice(diagnostics.message), "TF-Self: "), "fp.string.startsWith(fp.string.slice(d.message), \"TF-Self: \")");
	assert(fp.string.slice(diagnostics.hint) == selfHint, "fp.string.slice(d.hint) == selfHint");
	assert(diagnostics.subject == at(fixture, fixture.root, 2), "d.subject == at(f, f.root, 2)");

}

@system unittest { // a call whose argument is missing writes no partial Call/FunctionInputs and reports R-Unqual
	Fixture fixture;
	setUp(fixture, "std : namespace = {\n\tuse : (a: T, b: T) -> T\n}\nT : type = {}\nr : T = std.use(T, missing_name)\n");
	scope(exit) tearDown(fixture);
	immutable call = at(fixture, fixture.root, 2);
	assert(!resolveDeclaration(fixture.evaluation, call, null), "missing argument fails resolution");
	assert(!ecrs.context.hasComponent!(doir.core.components.ast.Call)(fixture.store, call), "no partial Call written when an argument is missing");
	assert(!ecrs.context.hasComponent!(doir.core.components.ast.FunctionInputs)(fixture.store, call), "no truncated FunctionInputs written when an argument is missing");
	assert(fp.dynarray.size(fixture.evaluation.diagnostics) == 1, "missing argument produces one diagnostic");
}
