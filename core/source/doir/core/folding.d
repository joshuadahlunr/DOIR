/// Folding comptime calls without a comptime host (`roadmap.md` Phase 5, `C-Call`): a call whose arguments are all comptime values is folded where it is declared.
/// A call of a host hook calls its `HostServices` entry (`H-Hook`, `H-Services`), a machine primitive's comptime body among them (`C-Interpret`); a call of a function whose body is straight-line, declarations and calls ending in `std.return` with no runtime `B-If`, `B-Loop` or label, is inlined (`C-Inline`): its parameters and declarations are bound in a frame of their own, each folded in order.
/// A `std.if` whose condition is a comptime value splices the block it picks (`C-Splice`), which is folded the same way until its `std.block_result`.
/// A declaration's folded value is its `Comptime`; one that hands back a type or function becomes an alias of it (`A-Bind`).
/// Anything else, a body with control flow or a call no hook implements, waits for a comptime host (`roadmap.md` Phase 7), and a declaration inside a function body is folded only when that body is, per call.
/// One fold runs at most `IL-Steps` calls, nested at most `IL-Chain` deep.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(fold(evaluation, ecrs.context.addEntity(store)) == Folding.notACall);
/// ---
module doir.core.folding;

static import std.typecons;

static import fp.dynarray;
static import fp.pointer;
static import fp.string;
version(unittest) static import fp.testing;

static import diagnose;

static import ecrs.context;

static import doir.core.host;
static import doir.core.host_names;
static import doir.core.limits;
static import doir.core.strings;
static import doir.core.evaluation;
static import doir.core.resolution;
static import doir.core.types;
static import doir.core.components.ast;
static import doir.core.components.semantics;

public import ecrs.registry : EntityId, invalidEntity;
public import doir.core.components.semantics : Comptime, ComptimeKind;

@nogc nothrow:

/// How a fold went.
enum Folding : ubyte {
	notACall, /// The declaration calls nothing.
	folded, /// It has its comptime value.
	failed, /// It cannot have one, reported, or an allocation was refused (`Evaluation.refused`).
	pending, /// It needs a comptime host, or an argument is not a comptime value the core knows.
}

/// How to fix a fold running past `IL-Steps`.
enum stepsHint = "make the comptime evaluation do less work, or move what it computes to runtime";

/// How to fix folds nested past `IL-Chain`.
enum depthHint = "call fewer comptime functions inside one another";


// --- values ------------------------------------------------------------------

// What an inlined body's parameters and declarations are bound to.
private struct Bound {
	EntityId e;
	Comptime value;
}

private struct Frame {
	Bound* bound;
}

private EntityId through(ref const ecrs.context.Context store, EntityId e) {
	foreach (hop; 0 .. doir.core.limits.maxChain) {
		auto alias_ = ecrs.context.findComponent!(doir.core.components.ast.Alias)(store, e);
		if (alias_ is null) return e;
		e = alias_.target;
	}
	return e;
}

/// The comptime value `e` has: what an inlined frame binds it to, its folded `Comptime`, its literal, or, for a type, a function or another binding a value can name, itself.
/// Returns null if it has none the core knows yet, such as a runtime value.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(valueOf(evaluation, ecrs.context.addEntity(store)).isNull);
/// ---
std.typecons.Nullable!Comptime valueOf(ref doir.core.evaluation.Evaluation evaluation, EntityId e) {
	auto store = evaluation.store;
	if (auto folded = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, e)) return typeof(return)(*folded);
	if (auto literal = ecrs.context.findComponent!(doir.core.components.ast.ConstantVal)(*store, e)) {
		// A number carries its type, which a primitive reads its width and kind from (C-Interpret).
		auto declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, e);
		immutable type = declared is null ? invalidEntity : through(*store, declared.type);
		final switch (literal.kind) {
			case doir.core.components.ast.ConstantVal.Kind.integer, doir.core.components.ast.ConstantVal.Kind.negativeInteger:
				return typeof(return)(Comptime([type], literal.integerValue, ComptimeKind.integer));
			case doir.core.components.ast.ConstantVal.Kind.float_: return typeof(return)(floatLiteral(*store, type, literal.floatValue));
			case doir.core.components.ast.ConstantVal.Kind.bytes: return typeof(return)(Comptime([invalidEntity], literal.bytesValue.value, ComptimeKind.bytes));
		}
	}
	immutable t = through(*store, e);
	doir.core.types.demand(evaluation, t);
	immutable target = through(*store, t);
	if (doir.core.types.shapeOf(*store, target) != doir.core.types.Shape.none) return typeof(return)(Comptime([target], 0, ComptimeKind.entity));
	// A function, a namespace or a block is named as the binding it is (C-FnType).
	auto type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, target);
	if (type !is null && doir.core.types.shapeOf(*store, through(*store, type.type)) == doir.core.types.Shape.function_) return typeof(return)(Comptime([target], 0, ComptimeKind.entity));
	return typeof(return).init;
}

// The value `e` has in `frame`, an inlined body's bindings, before the value it has anywhere.
private std.typecons.Nullable!Comptime valueIn(ref doir.core.evaluation.Evaluation evaluation, const(Frame)* frame, EntityId e) {
	if (frame !is null)
		foreach (ref b; fp.dynarray.slice(frame.bound))
			if (b.e == e) return typeof(return)(b.value);
	return valueOf(evaluation, e);
}


// --- what a callee is --------------------------------------------------------

// A float literal's value as the type it is declared with: rounded to binary32 for a 32-bit float (V-Literal).
private Comptime floatLiteral(ref const ecrs.context.Context store, EntityId type, double value) @trusted {
	auto definition = ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(store, type);
	if (definition !is null && definition.size == 32) {
		float narrowed = cast(float) value;
		return Comptime([type], *cast(uint*) &narrowed, ComptimeKind.float_);
	}
	return Comptime([type], *cast(ulong*) &value, ComptimeKind.float_);
}

// The path of `e` below std, the name its hook has, written into `buffer`; empty if it is not in std.
private const(char)[] pathBelowStd(ref doir.core.evaluation.Evaluation evaluation, EntityId e, ref char[256] buffer) {
	auto store = evaluation.store;
	EntityId[16] chain;
	size_t depth = 0;
	for (EntityId at = e; depth < chain.length;) {
		auto name = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, at);
		if (name is null) return null;
		if (doir.core.strings.text(*evaluation.strings, name.value) == "std") {
			auto root = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, at);
			if (root is null || doir.core.evaluation.levelOf(evaluation, root.parent) == fp.pointer.notFound) return null;
			break;
		}
		chain[depth++] = at;
		auto parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, at);
		if (parent is null) return null;
		at = parent.parent;
	}
	if (depth == 0 || depth == chain.length) return null;
	size_t length = 0;
	foreach_reverse (i, at; chain[0 .. depth]) {
		const spelled = doir.core.strings.text(*evaluation.strings, ecrs.context.getComponent!(doir.core.components.ast.Name)(*store, at).value);
		if (length + spelled.length + 1 > buffer.length) return null;
		fp.pointer.copy(buffer[length .. length + spelled.length], spelled);
		length += spelled.length;
		if (i != 0) buffer[length++] = '.';
	}
	return buffer[0 .. length];
}

// The hook `callee` is: a bodyless declaration of std that the host table implements (H-Hook); null otherwise.
private doir.core.host.Hook hookOf(ref doir.core.evaluation.Evaluation evaluation, EntityId callee, ref bool listed) {
	listed = false;
	if (ecrs.context.hasComponent!(doir.core.components.ast.Block)(*evaluation.store, callee)) return null;
	char[256] buffer;
	const path = pathBelowStd(evaluation, callee, buffer);
	if (path.length == 0) return null;
	foreach (name; doir.core.host_names.hookNames) listed |= name == path;
	return doir.core.host.find(doir.core.host.table, path, doir.core.host_names.hostRevision);
}

// --- folding -----------------------------------------------------------------

// Folds the call `d` holds, at `site`, its arguments read in `frame`; its value goes to `result`.
// bounded: `IL-Chain`, the depth `inline` asserts
private Folding foldCall(ref doir.core.evaluation.Evaluation evaluation, EntityId site, EntityId d, const(Frame)* frame, size_t depth, ref Comptime result) {
	auto store = evaluation.store;
	auto call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, d);
	if (call is null) return Folding.notACall;
	immutable callee = through(*store, call.callee);
	auto inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, d);
	Comptime* values = null;
	scope(exit) fp.dynarray.free(values);
	if (inputs !is null)
		foreach (a; fp.dynarray.slice(inputs.related)) {
			auto value = valueIn(evaluation, frame, a);
			if (value.isNull) return Folding.pending;
			if (!fp.dynarray.pushBack(values, value.get)) {
				evaluation.refused = true;
				return Folding.failed;
			}
		}
	if (++evaluation.steps > doir.core.limits.maxSteps) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "IL-Steps: this comptime evaluation runs more calls than IL-Steps allows", stepsHint); // a refusal sets `refused`
		return Folding.failed;
	}
	bool listed;
	auto hook = hookOf(evaluation, callee, listed);
	if (hook !is null) {
		auto given = fp.dynarray.slice(values);
		final switch (hook(&evaluation, site, d, callee, given.ptr, given.length, &result)) {
			case doir.core.host.HookResult.done: return Folding.folded;
			case doir.core.host.HookResult.failed: return Folding.failed;
			case doir.core.host.HookResult.pending: return Folding.pending;
		}
	}
	if (listed) return Folding.pending;
	return inline(evaluation, site, callee, fp.dynarray.slice(values), depth + 1, result);
}

// Binds `callee`'s explicit parameters to `values`, in order, in `frame`; false if they do not match.
private bool bindParameters(ref doir.core.evaluation.Evaluation evaluation, EntityId callee, const(Comptime)[] values, ref Frame frame) {
	auto store = evaluation.store;
	auto type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, callee);
	if (type is null) return false;
	immutable functionType = through(*store, type.type);
	if (doir.core.types.shapeOf(*store, functionType) != doir.core.types.Shape.function_) return false;
	immutable deduced = doir.core.resolution.builtinNamed(evaluation, "deduced_type");
	auto parameters = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(*store, functionType).related);
	size_t next = 0;
	foreach (p; parameters) {
		auto written = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, p);
		if (written !is null && through(*store, written.type) == deduced) continue;
		if (next >= values.length) return false;
		if (!fp.dynarray.pushBack(frame.bound, Bound(p, values[next++]))) {
			evaluation.refused = true;
			return false;
		}
	}
	// A deduced parameter is the type of the number a parameter it types is bound to (D-Deduce).
	foreach (p; parameters) {
		auto written = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, p);
		if (written is null || through(*store, written.type) != deduced) continue;
		foreach (ref b; fp.dynarray.slice(frame.bound)) {
			auto typed = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, b.e);
			if (typed is null || typed.type != p || (b.value.kind != ComptimeKind.integer && b.value.kind != ComptimeKind.float_) || b.value.entity == invalidEntity) continue;
			if (!fp.dynarray.pushBack(frame.bound, Bound(p, Comptime([b.value.entity], 0, ComptimeKind.entity)))) {
				evaluation.refused = true;
				return false;
			}
			break;
		}
	}
	return next == values.length;
}

// Folds `entries`, a body's or a spliced block's, in order, until the call of std's `terminator` hands its argument back: `return` for a body, `block_result` for a block (C-Splice).
// A comptime `std.if` splices the block its condition picks, and a block declaration runs only when spliced.
// bounded: `IL-Chain`, the depth `inline` asserts
private Folding runDeclarations(ref doir.core.evaluation.Evaluation evaluation, EntityId site, const(EntityId)[] entries, string terminator, ref Frame frame, size_t depth, ref Comptime result) {
	auto store = evaluation.store;
	foreach (e; entries) {
		// A body's declarations are resolved as declarations; their values are folded here, once per call.
		doir.core.types.demand(evaluation, e);
		if (ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, e)) continue;
		Comptime value;
		if (auto call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, e)) {
			char[256] buffer;
			const path = pathBelowStd(evaluation, through(*store, call.callee), buffer);
			auto inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, e);
			auto arguments = inputs is null ? null : fp.dynarray.slice(inputs.related);
			if (path == terminator) {
				auto handed = arguments.length != 1 ? typeof(valueIn(evaluation, null, e)).init : valueIn(evaluation, &frame, arguments[0]);
				if (handed.isNull) return Folding.pending;
				result = handed.get;
				return Folding.folded;
			}
			if (path == "if") {
				if (arguments.length != 3) return Folding.pending;
				auto condition = valueIn(evaluation, &frame, arguments[0]);
				if (condition.isNull || condition.get.kind != ComptimeKind.integer) return Folding.pending;
				auto chosen = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, condition.get.bits ? arguments[1] : arguments[2]);
				if (chosen is null) return Folding.pending;
				if (depth + 1 > evaluation.chainLimit) {
					cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "IL-Chain: comptime calls nest deeper than IL-Chain allows", depthHint); // a refusal sets `refused`
					return Folding.failed;
				}
				immutable spliced = runDeclarations(evaluation, site, fp.dynarray.slice(chosen.related), "block_result", frame, depth + 1, value);
				if (spliced != Folding.folded) return spliced;
			} else {
				immutable folded = foldCall(evaluation, site, e, &frame, depth, value);
				if (folded != Folding.folded) return folded;
			}
		} else {
			auto named = valueIn(evaluation, &frame, e);
			if (named.isNull) return Folding.pending;
			value = named.get;
		}
		if (!fp.dynarray.pushBack(frame.bound, Bound(e, value))) {
			evaluation.refused = true;
			return Folding.failed;
		}
	}
	return Folding.pending;
}

// Inlines `callee`'s straight-line body with its parameters bound to `values`, folding each declaration in order until `std.return` (C-Inline).
// bounded: `IL-Chain`, the depth it asserts
private Folding inline(ref doir.core.evaluation.Evaluation evaluation, EntityId site, EntityId callee, const(Comptime)[] values, size_t depth, ref Comptime result) {
	auto store = evaluation.store;
	auto body_ = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, callee);
	if (body_ is null) return Folding.pending;
	if (depth > evaluation.chainLimit) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "IL-Chain: comptime calls nest deeper than IL-Chain allows", depthHint); // a refusal sets `refused`
		return Folding.failed;
	}
	Frame frame;
	scope(exit) fp.dynarray.free(frame.bound);
	if (!bindParameters(evaluation, callee, values, frame)) return evaluation.refused ? Folding.failed : Folding.pending;
	return runDeclarations(evaluation, site, fp.dynarray.slice(body_.related), "return", frame, depth, result);
}

// Whether `d` is inside a function's body, where it is folded per call rather than where it is declared.
private bool insideBody(ref doir.core.evaluation.Evaluation evaluation, EntityId d) {
	auto store = evaluation.store;
	EntityId at = d;
	foreach (climb; 0 .. 2 * doir.core.limits.maxNesting + 2) {
		auto parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, at);
		if (parent is null) return false;
		at = parent.parent;
		auto type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, at);
		if (type !is null && doir.core.types.shapeOf(*store, through(*store, type.type)) == doir.core.types.Shape.function_ && ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, at)) return true;
	}
	return false;
}

/// Folds the call `declaration` holds where it is declared, if every argument is a comptime value (`C-Call`), writing its value as its `Comptime` and making it an alias of a type or function it hands back (`A-Bind`).
/// Its callee and arguments must already be resolved and typed.
/// Returns `Folding.notACall` for a declaration that calls nothing, `Folding.pending` for one inside a function body, with an argument the core does not know at comptime, or needing a comptime host, and `Folding.failed` for one that cannot fold, reported, and on a refused allocation, which sets `evaluation.refused`.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(fold(evaluation, ecrs.context.addEntity(store)) == Folding.notACall);
/// ---
Folding fold(ref doir.core.evaluation.Evaluation evaluation, EntityId declaration) {
	auto store = evaluation.store;
	if (!ecrs.context.hasComponent!(doir.core.components.ast.Call)(*store, declaration)) return Folding.notACall;
	if (evaluation.strings is null || insideBody(evaluation, declaration)) return Folding.pending;
	immutable priorSteps = evaluation.steps;
	if (priorSteps == 0) evaluation.steps = 0;
	scope(exit) if (priorSteps == 0) evaluation.steps = 0;
	Comptime value;
	immutable folded = foldCall(evaluation, declaration, declaration, null, 0, value);
	if (folded != Folding.folded) return folded;
	if (!ecrs.context.setComponent!(doir.core.components.semantics.Comptime)(*store, declaration, value)) {
		evaluation.refused = true;
		return Folding.failed;
	}
	if (value.kind != ComptimeKind.entity || value.entity == declaration) return Folding.folded;
	// A former, a modifier and a from_entity hand back an existing entity, so a destination of `type` or `_` becomes another name for it (A-Bind); any other holds it as a handle, a `std.meta.entity` value.
	auto written = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(*store, declaration);
	auto type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, declaration);
	immutable placeholder = written !is null && doir.core.strings.text(*evaluation.strings, written.name) == "_";
	immutable typed = type !is null && through(*store, type.type) == doir.core.resolution.builtinNamed(evaluation, "type");
	if (!placeholder && !typed) return Folding.folded;
	if (ecrs.context.setComponent!(doir.core.components.ast.Alias)(*store, declaration, doir.core.components.ast.Alias([value.entity]))) return Folding.folded;
	evaluation.refused = true;
	return Folding.failed;
}


// --- tests -------------------------------------------------------------------

version(unittest) {
	static import doir.core.parse;
	static import doir.core.positions;
	static import doir.core.semantics;

	private enum builtinText = "type : type = {}\ndeduced_type : type = {}\nnamespace : type = {}\nblock : type = {}\ncompiler : namespace = {\n\tbase_type : type\n\tpointer : type\n}\n";

	// A std with the hooks and a wrapper of each kind the tests fold, over two integer types.
	private enum stdText = "%1 : std.u64 = 1\n%8 : std.u64 = 8\n%64 : std.u64 = 64\n"
		~ "std : namespace = {\n\tu1 : type = compiler.base_type(%1, %1)\n\tu8 : type = compiler.base_type(%8, %8)\n\tu64 : type = compiler.base_type(%64, %64)\n\tbytes : type = compiler.pointer(u8)\n\tmeta : namespace = {\n\t\tentity : type = {}\n\t\tentity_of : (v: type) -> entity\n\t\tfrom_entity : (e: entity) -> type\n\t\ttypes : namespace = {\n\t\t\tpointer : (e: entity) -> entity\n\t\t\tpacked : (e: entity) -> entity\n\t\t\tis_packed : (e: entity) -> u1\n\t\t\tis_same_type : (a: entity, b: entity) -> u1\n\t\t\tsize_bits : (e: entity) -> u64\n\t\t}\n\t}\n"
		~ "\ttypes : namespace = {\n\t\tpointer : (in: type) -> type = {\n\t\t\te : meta.entity = meta.entity_of(in)\n\t\t\tout_entity : meta.entity = meta.types.pointer(e)\n\t\t\tout : type = meta.from_entity(out_entity)\n\t\t\t_ : _ = std.return(out)\n\t\t}\n"
		~ "\t\tpacked : (in: type) -> type = {\n\t\t\te : meta.entity = meta.entity_of(in)\n\t\t\tout_entity : meta.entity = meta.types.packed(e)\n\t\t\tout : type = meta.from_entity(out_entity)\n\t\t\t_ : _ = std.return(out)\n\t\t}\n"
		~ "\t\tis_packed : (in: type) -> u1 = {\n\t\t\te : meta.entity = meta.entity_of(in)\n\t\t\tanswer : u1 = meta.types.is_packed(e)\n\t\t\t_ : _ = std.return(answer)\n\t\t}\n"
		~ "\t\tbranching : (in: type) -> type = {\n\t\t\tchoice : block = {\n\t\t\t\t_ : _ = std.block_result(in)\n\t\t\t}\n\t\t\tflag : u1\n\t\t\tpicked : type = std.if(flag, choice, choice)\n\t\t\t_ : _ = std.return(picked)\n\t\t}\n"
		~ "\t\tpick : (flag: u1) -> u8 = {\n\t\t\tyes : block = {\n\t\t\t\tone : u8 = 1\n\t\t\t\t_ : _ = std.block_result(one)\n\t\t\t}\n\t\t\tno : block = {\n\t\t\t\tzero : u8 = 0\n\t\t\t\t_ : _ = std.block_result(zero)\n\t\t\t}\n\t\t\tout : u8 = std.if(flag, yes, no)\n\t\t\t_ : _ = std.return(out)\n\t\t}\n"
		~ "\t\tforever : (in: type) -> type = {\n\t\t\tagain : type = std.types.forever(in)\n\t\t\t_ : _ = std.return(again)\n\t\t}\n\t}\n"
		~ "\tdiagnostics : namespace = {\n\t\tassert : (condition: u1, message: bytes)\n\t}\n\treturn : (T: deduced type, value: T) -> T\n\tblock_result : (T: deduced type, value: T) -> T\n\tif : (condition: u1, then: block, else: block) -> _\n"
		~ "\tinteger : namespace = {\n\t\tadd : (T: deduced type, a: T, b: T) -> T\n\t\tdivide : (T: deduced type, a: T, b: T) -> T\n\t\tis_less : (T: deduced type, a: T, b: T) -> u1\n\t}\n}\n";

	private struct Fixture {
		ecrs.context.Context store;
		doir.core.strings.Strings strings;
		doir.core.positions.Positions positions;
		doir.core.evaluation.Evaluation evaluation;
		EntityId root;
	}

	private void setUp(ref Fixture f, const(char)[] text) {
		f.store = ecrs.context.create();
		f.evaluation = doir.core.evaluation.Evaluation(&f.store, &f.strings, &f.positions);
		f.root = doir.core.parse.parse(f.store, f.strings, f.positions, text).get.root;
		assert(doir.core.evaluation.addLevel(f.evaluation, f.root));
		assert(doir.core.evaluation.addLevel(f.evaluation, doir.core.parse.parse(f.store, f.strings, f.positions, stdText).get.root));
		assert(doir.core.evaluation.addLevel(f.evaluation, doir.core.parse.parse(f.store, f.strings, f.positions, builtinText).get.root));
	}

	private void tearDown(ref Fixture f) {
		doir.core.evaluation.free(f.evaluation);
		doir.core.positions.free(f.positions);
		doir.core.strings.free(f.strings);
		ecrs.context.free(f.store);
	}

	private EntityId entry(ref Fixture f, size_t i) {
		return ecrs.context.getComponent!(doir.core.components.ast.Block)(f.store, f.root).related[i];
	}
}

unittest { // hooks and straight-line wrappers fold, the destination aliasing a former's result, and modifiers are read where they are applied
	Fixture f;
	setUp(f, "record : type = {\n\ta : std_u8\n}\nstd_u8 : alias = std.u8\nfirst : type = std.types.pointer(std.u8)\nsecond : type = std.types.pointer(std.u8)\nbefore : std.u1 = std.types.is_packed(record)\n_ : type = std.types.packed(record)\nafter : std.u1 = std.types.is_packed(record)\nfe : std.meta.entity = std.meta.entity_of(first)\nse : std.meta.entity = std.meta.entity_of(second)\nsame : std.u1 = std.meta.types.is_same_type(fe, se)\nre : std.meta.entity = std.meta.entity_of(record)\nbits : std.u64 = std.meta.types.size_bits(re)\n");
	scope(exit) tearDown(f);
	foreach (i; 0 .. 12) assert(doir.core.semantics.evaluate(f.evaluation, entry(f, i), null));
	assert(fp.dynarray.length(f.evaluation.diagnostics) == 0);
	immutable first = through(f.store, entry(f, 2)), second = through(f.store, entry(f, 3));
	assert(first == second && doir.core.types.shapeOf(f.store, first) == doir.core.types.Shape.pointer, "one pointer per pointee, and each destination an alias of it (TF-Memo, A-Bind)");
	assert(valueOf(f.evaluation, entry(f, 4)).get.bits == 0 && valueOf(f.evaluation, entry(f, 6)).get.bits == 1, "a read above the modifier sees the type unmodified (M-Lexical)");
	assert(valueOf(f.evaluation, entry(f, 9)).get == Comptime([invalidEntity], 1, ComptimeKind.integer));
	assert(valueOf(f.evaluation, entry(f, 11)).get.bits == 8, "a packed record of one u8 is eight bits");
}

unittest { // a failed comptime assertion names its message; control flow and unimplemented hooks wait for a host; recursion stops at the chain limit
	Fixture f;
	setUp(f, "no : std.u1 = 0\nyes : std.u1 = 1\nmessage : std.bytes = \"T-Case: this must fail\"\n_ : std.u1 = std.diagnostics.assert(yes, message)\n_ : std.u1 = std.diagnostics.assert(no, message)\nbranched : type = std.types.branching(std.u8)\nlooped : type = std.types.forever(std.u8)\npicked : std.u8 = std.types.pick(yes)\ntwo : std.u8 = 250\nten : std.u8 = 10\nzero : std.u8 = 0\nsum : std.u8 = std.integer.add(two, ten)\nless : std.u1 = std.integer.is_less(ten, two)\nbroken : std.u8 = std.integer.divide(two, zero)\n");
	scope(exit) tearDown(f);
	f.evaluation.chainLimit = 8;
	assert(doir.core.semantics.evaluate(f.evaluation, entry(f, 3), null) && fp.dynarray.length(f.evaluation.diagnostics) == 0, "a true comptime assertion is nothing");
	assert(!doir.core.semantics.evaluate(f.evaluation, entry(f, 4), null));
	auto failed = f.evaluation.diagnostics[0];
	assert(fp.string.slice(failed.message) == "DG-Assert: T-Case: this must fail" && fp.string.slice(failed.hint) == doir.core.host.assertionHint && failed.subject == entry(f, 4));
	f.evaluation.pendingAt = invalidEntity;
	assert(doir.core.semantics.evaluate(f.evaluation, entry(f, 5), null) && f.evaluation.pendingAt != invalidEntity && !ecrs.context.hasComponent!(doir.core.components.semantics.Comptime)(f.store, entry(f, 5)), "a body with a block waits for a comptime host");
	assert(!doir.core.semantics.evaluate(f.evaluation, entry(f, 6), null));
	auto deep = f.evaluation.diagnostics[fp.dynarray.length(f.evaluation.diagnostics) - 1];
	assert(fp.string.startsWith(fp.string.slice(deep.message), "IL-Chain: ") && fp.string.slice(deep.hint) == depthHint);
	// A comptime `std.if` splices the block it picks (C-Splice), and primitives run with the spec's semantics at the operands' width (C-Interpret).
	foreach (i; 7 .. 13) assert(doir.core.semantics.evaluate(f.evaluation, entry(f, i), null));
	assert(valueOf(f.evaluation, entry(f, 7)).get.bits == 1);
	assert(valueOf(f.evaluation, entry(f, 11)).get.bits == 4, "250 + 10 wraps at 8 bits (N-Wrap)");
	assert(valueOf(f.evaluation, entry(f, 12)).get.bits == 1, "10 is less than 250 as a u8");
	assert(!doir.core.semantics.evaluate(f.evaluation, entry(f, 13), null));
	auto undefined = f.evaluation.diagnostics[fp.dynarray.length(f.evaluation.diagnostics) - 1];
	assert(fp.string.startsWith(fp.string.slice(undefined.message), "N-Undefined: ") && fp.string.slice(undefined.hint) == doir.core.host.undefinedHint && undefined.subject == entry(f, 13));
}
