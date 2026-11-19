/// The waterfall's evaluation state (`roadmap.md` Principle 10): which questions about which declarations have been answered, the stack of those being answered, and the diagnostics found.
/// The core walks a file in lexical order and answers each declaration once; a question that needs another's answer asks it on demand, so a forward reference is evaluated early (`R-Order`), and one that needs its own answer is a cycle, reported with its chain (`Q-Cycle`).
/// A chain longer than `IL-Chain` allows is reported where it crosses the limit, never a stack overflow.
///
/// Every entry point takes an optional `ReadLog`, null when the core runs alone, of the entities it read; DOIR's queries turn it into their `Reads`.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = Evaluation(&store);
/// scope(exit) free(evaluation);
/// immutable e = ecrs.context.addEntity(store);
/// assert(begin(evaluation, e, Question.value) == Begun.started);
/// end(evaluation, e, Question.value, true);
/// assert(begin(evaluation, e, Question.value) == Begun.answered);
/// ---
module doir.core.evaluation;

static import std.typecons;

static import fp.dynarray;
static import fp.io;
static import fp.pointer;
static import fp.string;
static import fp.tree;
version(unittest) static import fp.algorithms;
version(unittest) static import fp.testing;

static import diagnose;

static import ecrs.context;
static import ecrs.relation;
static import ecrs.tree;

static import doir.core.limits;
static import doir.core.strings;
static import doir.core.positions;
static import doir.core.diagnostics;
static import doir.core.components.ast;
static import doir.core.components.source;

public import ecrs.registry : EntityId, invalidEntity;

@nogc nothrow:


// --- types -------------------------------------------------------------------

/// The questions the core answers about an entity, each once.
enum Question : ubyte {
	value, /// What a declaration is: its resolved names, its type and its folded value; what `evaluateFile` asks of each declaration.
	resolution, /// What a name or alias resolves to (`A-Res`, `R-Unqual`).
	layout, /// A type's size, alignment and field offsets (`S-Field`).
	deduction, /// The types a function's deduced parameters take (`D-Deduce`).
}

/// How many kinds of `Question` there are.
enum size_t questionCount = Question.max + 1;

private immutable string[questionCount] questionNames = ["the value of", "the resolution of", "the layout of", "the deduction of"];

/// How far the answer to a question has got.
enum State : ubyte {
	unasked, /// Nothing has asked it.
	running, /// It is being answered, somewhere on the stack.
	answered, /// It has its answer.
	failed, /// It has none, and the reason was reported where it was found.
}

/// What `begin` found.
enum Begun : ubyte {
	started, /// The question is now running: find its answer, then `end` it.
	answered, /// It was already answered.
	failed, /// It has no answer: it failed before, it closes a cycle or crosses `IL-Chain` (both reported now), or an allocation was refused.
}

/// A question being answered.
struct Frame {
	mixin ecrs.relation.Relates!"entity";
	Question question; /// What is being asked of `entity`.
}

/// The entities an entry point read, in the order it read them, so a caller that memoizes the answer knows what it depends on.
struct ReadLog {
	EntityId* entities = null; /// An owned fp dynarray.
}

/// Frees what `log` owns.
///
/// Examples:
/// ---
/// ReadLog log;
/// free(log);
/// assert(log.entities is null);
/// ---
void free(ref ReadLog log) {
	fp.dynarray.free(log.entities);
}

/// A file the evaluation reads: the root block it was parsed under, its path and its text.
struct File {
	mixin ecrs.relation.Relates!"root";
	char* path = null; /// An owned fp string.
	char* text = null; /// An owned fp string.
}

/// How an evaluation reads a file a paste names (`I-Paste`): its text as an owned fp string, or null if it cannot be read.
alias ReadFile = std.typecons.Nullable!(char*) function(const(char)[] path) @nogc nothrow;

/// The evaluation of a store's declarations.
/// `strings` names declarations in messages, and `positions` orders a cycle's report from its lexically first member; either may be null, which describes entities by id and orders them by id.
struct Evaluation {
	ecrs.context.Context* store; /// The store being evaluated.
	doir.core.strings.Strings* strings = null; /// The store's interned names.
	doir.core.positions.Positions* positions = null; /// The order keys of its declarations' `LexicalPosition`s.
	size_t chainLimit = doir.core.limits.maxChain; /// How long a chain of answers may grow (`IL-Chain`); tests lower it.
	Frame* stack = null; /// The questions being answered, the latest last; an owned fp dynarray.
	State* states = null; /// Each question's state, at `entity * questionCount + question`; an owned fp dynarray, unasked past its end.
	doir.core.diagnostics.Diagnostic* diagnostics = null; /// What the evaluation reported, in the order it found it; owned.
	bool refused; /// Whether an allocation was refused, so some answer may be missing without a diagnostic.
	File* files = null; /// The files evaluated, each root with its path and text; owned, `addFile` adds one.
	EntityId* levels = null; /// The roots of the build's levels, the program's first and the builtin block's last (`R-Unqual`, `L-Tower`); owned, `addLevel` adds one.
	ReadFile readFile = &fp.io.readFile; /// How a paste reads its file.
	ulong steps; /// The calls the fold being run has made (`IL-Steps`).
	size_t freshUniques; /// How many fresh discriminators `doir.core.types.freshUnique` has handed out (`M-Distinct`).
	EntityId pendingAt = invalidEntity; /// The first entity a question about could not be answered here, such as one needing a comptime host (`roadmap.md` Phase 7), or `invalidEntity`.
	string pendingReason; /// Why `pendingAt`'s question could not be answered.
}

/// Frees what `evaluation` owns, its diagnostics included.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = Evaluation(&store);
/// free(evaluation);
/// assert(evaluation.states is null);
/// ---
void free(ref Evaluation evaluation) {
	foreach (ref file; fp.dynarray.slice(evaluation.files)) {
		fp.string.free(file.path);
		fp.string.free(file.text);
	}
	fp.dynarray.free(evaluation.files);
	fp.dynarray.free(evaluation.levels);
	fp.dynarray.free(evaluation.stack);
	fp.dynarray.free(evaluation.states);
	foreach (ref d; fp.dynarray.slice(evaluation.diagnostics)) doir.core.diagnostics.free(d);
	fp.dynarray.free(evaluation.diagnostics);
}


// --- files and levels --------------------------------------------------------

/// Adds the file parsed under `root`, read from `path`, taking ownership of `text`, an fp string.
/// Returns false on a refused allocation, leaving `text` the caller's.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import fp.string;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = Evaluation(&store);
/// scope(exit) free(evaluation);
/// immutable root = ecrs.context.addEntity(store);
/// assert(addFile(evaluation, root, "a.doir", fp.string.clone("x : T").get));
/// assert(fp.string.slice(fileOf(evaluation, root).path) == "a.doir");
/// ---
bool addFile(ref Evaluation evaluation, EntityId root, const(char)[] path, char* text) {
	assert(root != invalidEntity && fileOf(evaluation, root) is null, "doir.core.evaluation: a file added twice, or with no root");
	auto copied = fp.string.clone(path);
	if (copied.isNull) return false;
	if (fp.dynarray.pushBack(evaluation.files, File([root], copied.get, text))) return true;
	fp.string.free(copied.get);
	return false;
}

/// The file parsed under `root`, or null if none was added.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = Evaluation(&store);
/// scope(exit) free(evaluation);
/// assert(fileOf(evaluation, ecrs.context.addEntity(store)) is null);
/// ---
const(File)* fileOf(ref const Evaluation evaluation, EntityId root) {
	foreach (ref file; fp.dynarray.slice(evaluation.files))
		if (file.root == root) return &file;
	return null;
}

/// Adds `root` as the next level down: add the program's root first and the builtin block's last (`L-Tower`).
/// Returns false on a refused allocation, leaving the levels as they were.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = Evaluation(&store);
/// scope(exit) free(evaluation);
/// immutable program = ecrs.context.addEntity(store), builtin = ecrs.context.addEntity(store);
/// assert(addLevel(evaluation, program) && addLevel(evaluation, builtin));
/// assert(levelOf(evaluation, builtin) == 1);
/// ---
bool addLevel(ref Evaluation evaluation, EntityId root) {
	assert(root != invalidEntity && levelOf(evaluation, root) == fp.pointer.notFound, "doir.core.evaluation: a level added twice, or with no root");
	return fp.dynarray.pushBack(evaluation.levels, root);
}

/// Where `root` is among the levels, 0 for the program's, or `fp.pointer.notFound` if it roots none.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import fp.pointer;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = Evaluation(&store);
/// scope(exit) free(evaluation);
/// assert(levelOf(evaluation, ecrs.context.addEntity(store)) == fp.pointer.notFound);
/// ---
size_t levelOf(ref const Evaluation evaluation, EntityId root) {
	foreach (i, level; fp.dynarray.slice(evaluation.levels))
		if (level == root) return i;
	return fp.pointer.notFound;
}


// --- state -------------------------------------------------------------------

/// The state of `question` about `e`.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = Evaluation(&store);
/// scope(exit) free(evaluation);
/// assert(stateOf(evaluation, ecrs.context.addEntity(store), Question.layout) == State.unasked);
/// ---
State stateOf(ref const Evaluation evaluation, EntityId e, Question question) {
	assert(e != invalidEntity, "doir.core.evaluation: the state of no entity");
	immutable i = cast(size_t) e * questionCount + question;
	return i < fp.dynarray.length(evaluation.states) ? evaluation.states[i] : State.unasked;
}

// Sets the state of `question` about `e`; false on a refused allocation, leaving the states as they were.
private bool setState(ref Evaluation evaluation, EntityId e, Question question, State state) {
	immutable i = cast(size_t) e * questionCount + question;
	immutable had = fp.dynarray.length(evaluation.states);
	if (i >= had) {
		// Growth leaves the new elements as the allocator gave them.
		if (fp.dynarray.growToSize(evaluation.states, (cast(size_t) e + 1) * questionCount) is null) return false;
		evaluation.states[had .. fp.dynarray.length(evaluation.states)] = State.unasked;
	}
	evaluation.states[i] = state;
	return true;
}

/// Checks `evaluation`'s invariants: every frame on the stack is running, no question is on it twice, the stack is within `chainLimit`, and every running question is on the stack.
/// Returns false on the first one broken, for an `assert`.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = Evaluation(&store);
/// scope(exit) free(evaluation);
/// assert(validate(evaluation));
/// ---
bool validate(ref const Evaluation evaluation) {
	auto stack = fp.dynarray.slice(evaluation.stack);
	if (stack.length > evaluation.chainLimit) return false;
	foreach (i, frame; stack) {
		if (stateOf(evaluation, frame.entity, frame.question) != State.running) return false;
		foreach (other; stack[0 .. i])
			if (other.entity == frame.entity && other.question == frame.question) return false;
	}
	size_t running = 0;
	foreach (state; fp.dynarray.slice(evaluation.states)) running += state == State.running;
	return running == stack.length;
}


// --- reads -------------------------------------------------------------------

/// Records that the running entry point read `e`, into `log` unless it is null.
/// Returns false on a refused allocation, setting `evaluation.refused` and leaving `log` as it was.
///
/// Examples:
/// ---
/// static import fp.dynarray;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = Evaluation(&store);
/// scope(exit) free(evaluation);
/// ReadLog log;
/// scope(exit) free(log);
/// assert(read(evaluation, &log, 3) && read(evaluation, null, 4));
/// assert(log.entities[0] == 3 && fp.dynarray.length(log.entities) == 1);
/// ---
bool read(ref Evaluation evaluation, ReadLog* log, EntityId e) {
	assert(e != invalidEntity, "doir.core.evaluation: reading no entity");
	if (log is null || fp.dynarray.pushBack(log.entities, e)) return true;
	evaluation.refused = true;
	return false;
}


// --- reporting ---------------------------------------------------------------

/// Reports a diagnostic about `subject` (`invalidEntity` for none), with `hint` saying how to fix it and an annotation at each of `related`.
/// Returns false on a refused allocation, which loses the diagnostic and sets `evaluation.refused`.
///
/// Examples:
/// ---
/// static import fp.dynarray;
/// static import ecrs.context;
/// static import diagnose;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = Evaluation(&store);
/// scope(exit) free(evaluation);
/// assert(report(evaluation, invalidEntity, diagnose.Kind.error, "broken", "fix it"));
/// assert(fp.dynarray.length(evaluation.diagnostics) == 1);
/// ---
bool report(ref Evaluation evaluation, EntityId subject, diagnose.Kind kind, const(char)[] message, const(char)[] hint, const(doir.core.diagnostics.Related)[] related = null) {
	auto d = doir.core.diagnostics.create(subject, kind, message, hint, related);
	if (!d.isNull && fp.dynarray.pushBack(evaluation.diagnostics, d.get)) return true;
	if (!d.isNull) doir.core.diagnostics.free(d.get);
	evaluation.refused = true;
	return false;
}

/// Records that a question about `e` cannot be answered by this implementation yet, because of `reason`, such as a body that needs a comptime host to run (`roadmap.md` Phase 5).
/// Only the first is kept, so the evaluation goes on and a later error is still reported; a caller treats an evaluation with one as neither accepting nor rejecting its program.
/// It cannot fail.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = Evaluation(&store);
/// scope(exit) free(evaluation);
/// immutable e = ecrs.context.addEntity(store);
/// pending(evaluation, e, "it runs a loop at comptime");
/// pending(evaluation, ecrs.context.addEntity(store), "a later one");
/// assert(evaluation.pendingAt == e && evaluation.pendingReason == "it runs a loop at comptime");
/// ---
void pending(ref Evaluation evaluation, EntityId e, string reason) {
	assert(e != invalidEntity && reason.length, "doir.core.evaluation: pending with no entity or no reason");
	if (evaluation.pendingAt != invalidEntity) return;
	evaluation.pendingAt = e;
	evaluation.pendingReason = reason;
}

/// How to fix a `Q-Cycle` chain, the hint of its report.
enum cycleHint = "each answer in this chain needs the next, so none can be found; remove one of those dependencies to break the loop";

/// How to fix a chain longer than `IL-Chain` allows, the hint of its report.
enum chainHint = "shorten the chain of answers, such as by giving an intermediate result a declaration of its own";

// Appends a description of `frame` to `into`, such as "the layout of `node`"; false on refusal.
private bool describe(ref const Evaluation evaluation, Frame frame, ref char* into) {
	if (!fp.string.concatenate(into, questionNames[frame.question])) return false;
	auto name = ecrs.context.findComponent!(doir.core.components.ast.Name)(*evaluation.store, frame.entity);
	if (name !is null && evaluation.strings !is null) {
		const spelled = doir.core.strings.text(*evaluation.strings, name.value);
		return fp.string.concatenate(into, " `") && fp.string.concatenate(into, spelled) && fp.string.concatenate(into, "`");
	}
	auto id = fp.string.format(" entity %llu", cast(ulong) frame.entity);
	if (id.isNull) return false;
	scope(exit) fp.string.free(id.get);
	return fp.string.concatenate(into, fp.string.slice(id.get));
}

// Whether `a` comes before `b`, by order key where both have one and `positions` is known, otherwise by id.
private bool before(ref const Evaluation evaluation, EntityId a, EntityId b) {
	if (evaluation.positions !is null) {
		auto x = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*evaluation.store, a);
		auto y = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*evaluation.store, b);
		if (x !is null && y !is null && x.at != y.at) return doir.core.positions.precedes(*evaluation.positions, x.at, y.at);
	}
	return a < b;
}

// Builds a cycle's message from `chain`, a rotation starting at its lexically first member, and the annotation at every other member; false on refusal.
private bool describeCycle(ref const Evaluation evaluation, const(Frame)[] chain, ref char* message, ref char** notes) {
	if (!fp.string.concatenate(message, "Q-Cycle: ")) return false;
	foreach (i, frame; chain) {
		if (!describe(evaluation, frame, message) || !fp.string.concatenate(message, " needs ")) return false;
		if (i == 0) continue;
		char* note = null;
		if (!fp.string.concatenate(note, "this is ") || !describe(evaluation, frame, note) || !fp.string.concatenate(note, ", which needs ")
			|| !describe(evaluation, chain[(i + 1) % chain.length], note) || !fp.dynarray.pushBack(notes, note)) {
			fp.string.free(note);
			return false;
		}
	}
	return describe(evaluation, chain[0], message);
}

// Reports the cycle the frames from `from` up close, back to `from` (Q-Cycle), starting it at its lexically first member so every demand order reports one chain.
private bool reportCycle(ref Evaluation evaluation, size_t from) {
	auto frames = fp.dynarray.slice(evaluation.stack)[from .. $];
	assert(frames.length > 0, "doir.core.evaluation: a cycle of no frames");
	size_t head = 0;
	foreach (i, frame; frames) if (before(evaluation, frame.entity, frames[head].entity)) head = i;
	Frame* chain = null;
	scope(exit) fp.dynarray.free(chain);
	foreach (i; 0 .. frames.length)
		if (!fp.dynarray.pushBack(chain, frames[(head + i) % frames.length])) {
			evaluation.refused = true;
			return false;
		}
	char* message = null;
	char** notes = null;
	doir.core.diagnostics.Related* related = null;
	scope(exit) {
		fp.string.free(message);
		foreach (note; fp.dynarray.slice(notes)) fp.string.free(note);
		fp.dynarray.free(notes);
		fp.dynarray.free(related);
	}
	bool built = describeCycle(evaluation, fp.dynarray.slice(chain), message, notes);
	foreach (i, note; fp.dynarray.slice(notes)) built = built && fp.dynarray.pushBack(related, doir.core.diagnostics.Related([chain[i + 1].entity], fp.string.slice(note)));
	if (built) return report(evaluation, chain[0].entity, diagnose.Kind.error, fp.string.slice(message), cycleHint, fp.dynarray.slice(related));
	evaluation.refused = true;
	return false;
}

// Reports that answering `frame` would grow the chain past `chainLimit` (IL-Chain), annotating where the chain started.
private bool reportChain(ref Evaluation evaluation, Frame frame) {
	auto message = fp.string.format("IL-Chain: %s needs a chain of more than %llu answers, each needing the next, at ", "answering".ptr, cast(ulong) evaluation.chainLimit);
	if (message.isNull) {
		evaluation.refused = true;
		return false;
	}
	char* text = message.get;
	scope(exit) fp.string.free(text);
	if (!describe(evaluation, frame, text)) {
		evaluation.refused = true;
		return false;
	}
	immutable start = evaluation.stack[0].entity;
	immutable doir.core.diagnostics.Related[1] origin = [doir.core.diagnostics.Related([start], "the chain starts here")];
	return report(evaluation, frame.entity, diagnose.Kind.error, fp.string.slice(text), chainHint, start == frame.entity ? null : origin[]);
}


// --- answering ---------------------------------------------------------------

/// Starts answering `question` about `e`, pushing it on the stack, unless it was answered or failed before.
/// A question already running closes a cycle, reported with its chain (`Q-Cycle`), and one past `chainLimit` crosses `IL-Chain`, reported at it; both give `Begun.failed`, as does a refused allocation, which sets `evaluation.refused`.
/// Only `Begun.started` must be followed by `end`.
///
/// Examples:
/// ---
/// static import fp.dynarray;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = Evaluation(&store);
/// scope(exit) free(evaluation);
/// immutable a = ecrs.context.addEntity(store);
/// assert(begin(evaluation, a, Question.layout) == Begun.started);
/// assert(begin(evaluation, a, Question.layout) == Begun.failed);
/// end(evaluation, a, Question.layout, false);
/// assert(fp.dynarray.length(evaluation.diagnostics) == 1);
/// ---
Begun begin(ref Evaluation evaluation, EntityId e, Question question) {
	assert(evaluation.chainLimit > 0, "doir.core.evaluation: a chain limit of zero");
	final switch (stateOf(evaluation, e, question)) {
		case State.answered: return Begun.answered;
		case State.failed: return Begun.failed;
		case State.running:
			foreach (i, frame; fp.dynarray.slice(evaluation.stack))
				if (frame.entity == e && frame.question == question) {
					cast(void) reportCycle(evaluation, i); // a refusal sets `refused`
					return Begun.failed;
				}
			assert(false, "doir.core.evaluation: a running question that is not on the stack");
		case State.unasked: break;
	}
	immutable frame = Frame([e], question);
	if (fp.dynarray.length(evaluation.stack) >= evaluation.chainLimit) {
		cast(void) reportChain(evaluation, frame); // a refusal sets `refused`
		return Begun.failed;
	}
	if (!fp.dynarray.pushBack(evaluation.stack, frame)) {
		evaluation.refused = true;
		return Begun.failed;
	}
	if (!setState(evaluation, e, question, State.running)) {
		fp.dynarray.removeLast(evaluation.stack);
		evaluation.refused = true;
		return Begun.failed;
	}
	return Begun.started;
}

/// Finishes answering `question` about `e`, the latest question `begin` started, as answered or failed.
/// A failure must already have been reported, or have come from a refused allocation or a question it needed failing.
/// It cannot fail: `begin` made room for the state it sets.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = Evaluation(&store);
/// scope(exit) free(evaluation);
/// immutable a = ecrs.context.addEntity(store);
/// assert(begin(evaluation, a, Question.value) == Begun.started);
/// end(evaluation, a, Question.value, false);
/// assert(stateOf(evaluation, a, Question.value) == State.failed);
/// ---
void end(ref Evaluation evaluation, EntityId e, Question question, bool answered) {
	immutable depth = fp.dynarray.length(evaluation.stack);
	assert(depth > 0 && evaluation.stack[depth - 1].entity == e && evaluation.stack[depth - 1].question == question, "doir.core.evaluation: ending a question that is not the latest begun");
	fp.dynarray.removeLast(evaluation.stack);
	immutable set = setState(evaluation, e, question, answered ? State.answered : State.failed);
	assert(set, "doir.core.evaluation: begin made room for every state end sets");
}

/// Calls `answer(evaluation, e)` with every declaration below `root`, in lexical order: preorder, each block's entries in source order (`C-Order`).
/// `answer` begins and ends `Question.value` itself, so a declaration a forward reference already evaluated is answered at once (`R-Order`).
/// Returns false if blocks nest deeper than `IL-Nest` allows, which no parse builds, or if `evaluation.refused` is set when it ends; a declaration that fails is reported by `answer`, not here.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.builders;
/// static import doir.core.strings;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto root = doir.core.builders.createRoot(store);
/// immutable x = doir.core.builders.pushDeclaration(root, doir.core.strings.StringId(1));
/// auto evaluation = Evaluation(&store);
/// scope(exit) free(evaluation);
/// size_t seen = 0;
/// assert(evaluateFile!((ref Evaluation, EntityId e) { seen += e == x; return true; })(evaluation, root.block));
/// assert(seen == 1);
/// ---
bool evaluateFile(alias answer)(ref Evaluation evaluation, EntityId root) {
	alias Tree = ecrs.tree.View!(doir.core.components.ast.Block, doir.core.limits.maxNesting + 1);
	auto declarations = fp.tree.nodes!(fp.tree.Order.preorder)(Tree(evaluation.store), root);
	foreach (e; declarations)
		if (e != root) cast(void) answer(evaluation, e); // a failure is reported by `answer`
	assert(fp.dynarray.length(evaluation.stack) == 0, "doir.core.evaluation: an answer left a question running");
	return declarations.walk.status == fp.tree.Status.ok && !evaluation.refused;
}


// --- tests -------------------------------------------------------------------

version(unittest) {
	// A synthetic program: declaration `i` needs the declarations in `needs[i]`, and its answer is one more than the sum of theirs.
	private struct Program {
		EntityId[] declarations;
		ubyte[][] needs;
		ulong[] values;
	}

	// Answers `e` as `Program` says, reading what it needs through `log`.
	// bounded: `IL-Chain`, through `begin`
	private bool answerOf(ref Evaluation evaluation, ref Program program, EntityId e, ReadLog* log) {
		immutable i = cast(size_t) (e - program.declarations[0]);
		final switch (begin(evaluation, e, Question.value)) {
			case Begun.answered: return true;
			case Begun.failed: return false;
			case Begun.started: break;
		}
		ulong value = 1;
		bool answered = true;
		foreach (n; program.needs[i]) {
			immutable needed = program.declarations[n];
			answered = read(evaluation, log, needed) && answerOf(evaluation, program, needed, null) && answered;
			value += program.values[n];
		}
		if (answered) program.values[i] = value;
		end(evaluation, e, Question.value, answered);
		assert(validate(evaluation));
		return answered;
	}

	// The model: whether declaration `i` reaches a cycle through what it needs, by a depth-first search; `marks` is 1 on the path, 2 done and acyclic, 3 done and cyclic.
	// bounded: the program's declarations, each entered once
	private bool reachesCycle(const ubyte[][] needs, size_t i, ubyte[] marks) {
		if (marks[i] == 1) return true;
		if (marks[i] == 2) return false;
		if (marks[i] == 3) return true;
		marks[i] = 1;
		bool cyclic = false;
		foreach (n; needs[i]) cyclic = reachesCycle(needs, n, marks) || cyclic;
		marks[i] = cyclic ? 3 : 2;
		return cyclic;
	}
}

unittest { // seeded: in lexical order, in a random demand order and with read logs, the answers, failures and cycle reports agree with a model
	static import doir.core.builders;
	enum count = 12;
	auto random = fp.algorithms.createRandom(0xE7A1);
	foreach (round; 0 .. 200) {
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		auto root = doir.core.builders.createRoot(store);
		EntityId[count] declarations;
		foreach (ref d; declarations) d = doir.core.builders.pushDeclaration(root, doir.core.strings.unnamed);
		assert(declarations[count - 1] == declarations[0] + count - 1, "the test indexes declarations by id");
		ubyte[][count] needs;
		ubyte[3][count] storage;
		foreach (i; 0 .. count) {
			immutable n = fp.algorithms.randomBelow(random, 3);
			foreach (k; 0 .. n) storage[i][k] = cast(ubyte) fp.algorithms.randomBelow(random, count);
			needs[i] = storage[i][0 .. n];
		}
		ubyte[count] marks = 0;
		bool[count] cyclic;
		foreach (i; 0 .. count) cyclic[i] = reachesCycle(needs[], i, marks[]);

		ulong[count][3] values;
		size_t[3] reports;
		foreach (order; 0 .. 3) {
			auto evaluation = Evaluation(&store);
			scope(exit) free(evaluation);
			auto program = Program(declarations[], needs[], values[order][]);
			ReadLog log;
			scope(exit) free(log);
			if (order == 0) assert(evaluateFile!((ref Evaluation ev, EntityId e) => answerOf(ev, program, e, null))(evaluation, root.block));
			else {
				size_t[count] demand;
				foreach (i; 0 .. count) demand[i] = i;
				foreach (i; 0 .. count) {
					immutable j = i + fp.algorithms.randomBelow(random, count - i);
					immutable t = demand[i];
					demand[i] = demand[j];
					demand[j] = t;
				}
				foreach (i; demand) {
					fp.dynarray.clear(log.entities);
					immutable asked = stateOf(evaluation, declarations[i], Question.value) != State.unasked;
					cast(void) answerOf(evaluation, program, declarations[i], order == 2 ? &log : null);
					if (order != 2) continue;
					// The log holds exactly what a first answer read, and nothing for one already answered.
					auto logged = fp.dynarray.slice(log.entities);
					assert(logged.length == (asked ? 0 : needs[i].length));
					foreach (k, e; logged) assert(e == declarations[needs[i][k]]);
				}
			}
			foreach (i; 0 .. count) assert((stateOf(evaluation, declarations[i], Question.value) == State.failed) == cyclic[i]);
			foreach (ref d; fp.dynarray.slice(evaluation.diagnostics)) {
				assert(fp.string.startsWith(fp.string.slice(d.message), "Q-Cycle: ") && fp.string.slice(d.hint) == cycleHint);
				assert(cyclic[d.subject - declarations[0]]);
				foreach (ref a; fp.dynarray.slice(d.annotations)) assert(cyclic[a.target - declarations[0]] && fp.string.slice(a.message).length);
			}
			reports[order] = fp.dynarray.length(evaluation.diagnostics);
			assert(!evaluation.refused && validate(evaluation));
		}
		assert(values[0] == values[1] && values[0] == values[2], "every demand order gives every answer the same value");
		bool anyCycle = false;
		foreach (c; cyclic) anyCycle |= c;
		foreach (r; reports) assert((r > 0) == anyCycle);
	}
}

unittest { // a cycle is reported once, from its lexically first member, with each other member annotated; a long chain is IL-Chain
	static import doir.core.builders;
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto root = doir.core.builders.createRoot(store);
	immutable a = doir.core.builders.pushDeclaration(root, doir.core.strings.intern(strings, "a"));
	immutable b = doir.core.builders.pushDeclaration(root, doir.core.strings.intern(strings, "b"));
	immutable EntityId[2] starts = [b, a];
	foreach (start; starts) {
		auto evaluation = Evaluation(&store, &strings);
		scope(exit) free(evaluation);
		immutable other = start == a ? b : a;
		assert(begin(evaluation, start, Question.resolution) == Begun.started);
		assert(begin(evaluation, other, Question.resolution) == Begun.started);
		assert(begin(evaluation, start, Question.resolution) == Begun.failed);
		end(evaluation, other, Question.resolution, false);
		end(evaluation, start, Question.resolution, false);
		assert(begin(evaluation, other, Question.resolution) == Begun.failed, "a failed question is not asked again");
		assert(fp.dynarray.length(evaluation.diagnostics) == 1);
		auto d = evaluation.diagnostics[0];
		assert(d.subject == a, "the chain starts at its lexically first member, whichever was asked first");
		assert(fp.string.slice(d.message) == "Q-Cycle: the resolution of `a` needs the resolution of `b` needs the resolution of `a`");
		assert(fp.dynarray.length(d.annotations) == 1 && d.annotations[0].target == b);
		assert(fp.string.slice(d.annotations[0].message) == "this is the resolution of `b`, which needs the resolution of `a`");
	}

	// Past the chain limit, the question that crosses it is reported, annotated with where the chain started.
	auto evaluation = Evaluation(&store, &strings);
	scope(exit) free(evaluation);
	evaluation.chainLimit = 1;
	assert(begin(evaluation, a, Question.layout) == Begun.started);
	assert(begin(evaluation, b, Question.layout) == Begun.failed);
	end(evaluation, a, Question.layout, false);
	auto d = evaluation.diagnostics[0];
	assert(d.subject == b && fp.string.startsWith(fp.string.slice(d.message), "IL-Chain: ") && fp.string.slice(d.hint) == chainHint);
	assert(d.annotations[0].target == a && fp.string.slice(d.annotations[0].message) == "the chain starts here");
}

unittest { // a refused allocation fails the question, sets refused, and leaves the stack and states consistent
	static import doir.core.builders;
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto root = doir.core.builders.createRoot(store);
	immutable a = doir.core.builders.pushDeclaration(root, doir.core.strings.unnamed);
	for (size_t budget = 0;; ++budget) {
		auto evaluation = Evaluation(&store);
		scope(exit) free(evaluation);
		auto allocator = fp.testing.limitAllocations(budget);
		immutable begun = begin(evaluation, a, Question.value);
		immutable cycled = begun == Begun.started ? begin(evaluation, a, Question.value) : Begun.failed;
		if (begun == Begun.started) end(evaluation, a, Question.value, false);
		fp.testing.restoreAllocator(allocator);
		assert(validate(evaluation));
		assert(begun == Begun.started || evaluation.refused);
		if (begun == Begun.started && cycled == Begun.failed && fp.dynarray.length(evaluation.diagnostics) == 1) {
			assert(!evaluation.refused);
			break;
		}
	}
}
