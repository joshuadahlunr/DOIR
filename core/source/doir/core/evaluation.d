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
/// immutable entity = ecrs.context.addEntity(store);
/// assert(begin(evaluation, entity, Question.value) == Begun.started);
/// end(evaluation, entity, Question.value, Answer.answered);
/// assert(begin(evaluation, entity, Question.value) == Begun.answered);
/// ---
module doir.core.evaluation;

static import diagnose;
static import doir.core.components.ast;
static import doir.core.components.semantics;
static import doir.core.components.source;
static import doir.core.components.types;
static import doir.core.diagnostics;
static import doir.core.host;
static import doir.core.limits;
static import doir.core.positions;
static import doir.core.profile;
static import doir.core.std.memory;
static import doir.core.strings;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;
static import fp.dynarray;
static import fp.io;
static import fp.lifecycle;
static import fp.pointer;
static import fp.string;
static import std.typecons;

version(unittest) static import fp.algorithms;
version(unittest) static import fp.testing;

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
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) entities; /// An owned fp dynarray.
}

/// Frees what `log` owns.
///
/// Params:
///   log = Optional read log for dependency tracking, or null.
/// Examples:
/// ---
/// ReadLog log;
/// free(log);
/// assert(log.entities.isNull);
/// ---
void free(ref ReadLog log) {
	fp.dynarray.free(log.entities);
}

/// Removes what one writer wrote of component `component` on `entity`, as a caller that owns the core's writes strips them before re-running it.
alias StripFunction = void function(ref ecrs.context.Context store, ecrs.registry.EntityId entity, size_t component, ecrs.registry.EntityId owner) @nogc nothrow;

/// Hashes what one writer wrote of component `component` on `entity`, so a re-run that writes the same thing is seen to.
alias HashFunction = size_t function(ref const ecrs.context.Context store, ecrs.registry.EntityId entity, size_t component, ecrs.registry.EntityId owner) @nogc nothrow;

/// A component an entry point wrote on `entity`, with how to remove and hash what it wrote, for a caller that owns the core's writes, as DOIR's queries do.
struct Written {
	mixin ecrs.relation.Relates!"entity";
	size_t component; /// Its libECRS component id.
	StripFunction strip; /// Removes it, or the writer's entries of a log.
	HashFunction hash; /// Hashes it, or the writer's entries of a log.
}

/// The components an entry point wrote, in the order it wrote them.
struct WriteLog {
	fp.dynarray.DynamicArray!Written items; /// An owned fp dynarray.
}

/// Frees what `log` owns.
///
/// Params:
///   log = The write log.
/// Examples:
/// ---
/// WriteLog log;
/// free(log);
/// assert(log.items.isNull);
/// ---
void free(ref WriteLog log) {
	fp.dynarray.free(log.items);
}

/// Evaluates `declaration`'s value for the core, in place of evaluating it here, when the caller memoizes each declaration's answer itself, as DOIR's queries do; false if it could not be answered.
alias DemandHook = bool function(void* context, ecrs.registry.EntityId declaration) @nogc nothrow;

/// Creates an entity the core makes while evaluating, such as a constructed type, for a caller that owns what it creates; `invalidEntity` on refusal.
alias CreateHook = ecrs.registry.EntityId function(void* context, ecrs.registry.EntityId origin) @nogc nothrow;

/// Resolves a formal type parameter to its bound type while lowering folds a specialized body (`C-Specialize`); returns `type` unchanged if unbound.
alias TypeHook = ecrs.registry.EntityId function(void* context, ecrs.registry.EntityId type) @nogc nothrow;

/// Loads, evaluates, and freezes the imported file at `resolvedPath` for `level` when the caller supplies its own module loader/cache; returns `invalidEntity` on failure or refusal.
alias ImportHook = ecrs.registry.EntityId function(void* context, ecrs.registry.EntityId site, const(char)[] resolvedPath, size_t level) @nogc nothrow;

/// Hydrates a `LazyBody` function entity from its loaded `.bin.doir` Tier 2 storage on demand; returns false on error or refusal.
alias HydrateBodyHook = bool function(ref Evaluation evaluation, ecrs.registry.EntityId entity) @nogc nothrow;

/// Releases the opaque loaded `.bin.doir` module registry owned by an `Evaluation`.
alias FreeModulesHook = void function(void* registry) @nogc nothrow;

/// Target-specific comptime reads observed while evaluating a module, deciding whether its `.bin.doir` is portable across all backends (`none`) or target-fingerprinted.
enum TargetSensitivity : uint {
	none = 0, /// No target-specific comptime reads observed; reusable across all backends.
	machineNamespace = 1 << 0, /// Read a declaration inside `machine.*`.
	osNamespace = 1 << 1, /// Folded a comptime call inside `std.os.*`.
	pointerWidth = 1 << 2, /// Queried a pointer or pointer-sized layout or optional numeric availability at comptime.
	commandLineDefine = 1 << 3, /// Read a `-D` command-line define.
	dependencyTargetSpecific = 1 << 4, /// Imported a non-portable `.bin.doir` module.
}

/// A finished imported module cached per `(path, level)` (`I-Import`, `L-Tower`).
struct ImportedModule {
	mixin ecrs.relation.Relates!"root";
	size_t level = 0; /// Level index into which this file was imported.
	fp.string.String path; /// Canonical resolved path; owned.
}

/// An import currently in progress on the evaluation stack, for `Q-Cycle` detection across files.
struct ActiveImport {
	mixin ecrs.relation.Relates!"site";
	size_t level = 0; /// Level index into which this import is running.
	fp.string.String path; /// Canonical resolved path; owned.
}

/// A file the evaluation reads: the root block it was parsed under, its path and its text.
struct File {
	mixin ecrs.relation.Relates!"root";
	fp.string.String path; /// An owned fp string.
	fp.string.String text; /// An owned fp string.
}

/// How an evaluation reads a file a paste names (`I-Paste`): its text as an owned fp string, or null if it cannot be read.
alias ReadFile = std.typecons.Nullable!(fp.string.String) function(const(char)[] path) @nogc nothrow;

/// Stateful file reader override (e.g. LSP open-document shadowing) invoked before `readFile`; returns empty `Nullable` if unreadable.
alias ReadFileHook = std.typecons.Nullable!(fp.string.String) function(void* context, const(char)[] path) @nogc nothrow;

/// Predicate reporting whether a bodyless function prototype is bound to an embedder-supplied external C callback (`I-Extern`, `L-Embed`).
alias ExternalSymbolHook = bool function(void* context, ecrs.registry.EntityId callee) @nogc nothrow;

/// Optional `P-Full` hook parsing `input` with PEG grammar `pegSource` into DOIR's ECRS CST (`AT-Core` IDs 24..28, `I-Language`).
alias ParsePegCstHook = ecrs.registry.EntityId function(void* context, ref Evaluation evaluation, ecrs.registry.EntityId site, const(char)[] pegSource, const(char)[] input) @nogc nothrow;

/// Callback collecting overload set members visible at `at` in position order, deduplicated (`TF-Overload`, `C-Order`).
alias OverloadsHook = bool function(void* context, ecrs.registry.EntityId setEntity, doir.core.positions.Position at, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) members) @nogc nothrow;

/// Status returned by `ResolveOverloadHook` (`TF-Overload`).
enum OverloadStatus : ubyte {
	resolved, /// A single winning member was chosen.
	failed, /// Ambiguous or zero viable members (diagnostic already reported), or allocation refused.
	perSpecialization, /// An argument has a generic enclosing type parameter (`C-Specialize`).
	pending, /// An argument type or candidate signature is not ready yet.
}

/// Result returned by `selectOverload` and `ResolveOverloadHook` (`TF-Overload`).
struct OverloadSelection {
	ecrs.registry.EntityId chosen = ecrs.registry.invalidEntity; /// Winning member function entity, or `invalidEntity`.
	OverloadStatus status = OverloadStatus.failed; /// Resolution status.
}

/// Callback resolving a call to overload set `setEntity` at `(call, at)`, returning the winning member and status (`TF-Overload`).
alias ResolveOverloadHook = OverloadSelection function(void* context, ecrs.registry.EntityId call, ecrs.registry.EntityId setEntity, doir.core.positions.Position at) @nogc nothrow;

/// Callback validating termination of an evaluated block (`WF-Term`, `L-Entry`); returns false only on allocation refusal.
alias BlockCheckHook = bool function(void* context, ref Evaluation evaluation, ecrs.registry.EntityId block) @nogc nothrow;

/// Callback ensuring `block`'s `NameIndex` is built and checked (`WF-Unique`, `R-Merge`); returns false on refusal.
alias IndexBlockHook = bool function(void* context, ecrs.registry.EntityId block, size_t depth) @nogc nothrow;

/// Callback recording an entity read for memoized queries (`Q-Library`); returns false on allocation refusal.
alias ReadEntityHook = bool function(void* context, ecrs.registry.EntityId entity) @nogc nothrow;

/// Callback evaluating a `compiler.levels.bind_query` function through the memoized query engine (`Q-Library`, `M-Freeze`).
alias BoundQueryHook = doir.core.host.HookResult function(void* context, ref Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId call, ecrs.registry.EntityId routine, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @nogc nothrow;

/// Callback executing `BlockPasses` (`OPT-Block`) attached to `block` immediately before lowering flattens it; returns false on pass error or refusal.
alias BlockPassesHook = bool function(void* context, ref Evaluation evaluation, ecrs.registry.EntityId block) @nogc nothrow;

/// Thin demand-hook table separating zero-overhead `DOIRcore` (`WaterfallDemand`, all hooks null) from memoized incremental `DOIR` (`QueryDemand`, backed by `doir.semantics.Semantics`).
struct DemandHooks {
	void* context = null; /// Borrowed demand-engine context forwarded to every non-null hook.
	DemandHook ensureEvaluated = null; /// Evaluates another declaration on demand (`R-Order`, `Q-Cycle`).
	CreateHook createEntity = null; /// Creates a query-owned entity derived from an origin (`IR-Determinism`).
	ReadEntityHook recordRead = null; /// Records an entity read into the active memoized query (`Q-Library`).
	BoundQueryHook evalBoundQuery = null; /// Evaluates a `bind_query` function through the memoized query engine (`Q-Library`).
	void* boundQueryContext = null; /// Context forwarded to `evalBoundQuery` (e.g. `doir.build.Build*`).
	OverloadsHook readOverloads = null; /// Collects visible overload-set members at a position (`TF-Overload`).
	ResolveOverloadHook resolveOverload = null; /// Resolves an overload-set call at `(call, position)` (`TF-Overload`).
	BlockCheckHook checkBlock = null; /// Validates block termination (`WF-Term`, `L-Entry`).
	IndexBlockHook indexBlock = null; /// Builds and checks a block's `NameIndex` (`WF-Unique`, `R-Merge`).
	BlockPassesHook runBlockPasses = null; /// Runs per-block `BlockPasses` schedules immediately before lowering flattens `block` (`OPT-Block`).
	void* blockPassesContext = null; /// Context forwarded to `runBlockPasses`.
}

/// A memoized aggregate layout in bits for an entity read at `doir.core.positions.end`.
struct CachedLayout {
	ulong size; /// Aggregate size in bits.
	ulong alignment; /// Aggregate alignment in bits.
	bool valid; /// Whether this slot holds a computed layout.
}

/// Kind of frame on `Evaluation.comptimeTrace` (`--trace-comptime`).
enum ComptimeTraceKind : ubyte {
	call, /// A comptime function invocation (`C-Interpret`, `C-Call`).
	specialization, /// A specialization or inline lowering expansion (`C-Specialize`, `C-Inline`).
}

/// One active comptime call or specialization frame recorded when `Evaluation.traceComptime` is enabled.
struct ComptimeTraceFrame {
	mixin ecrs.relation.Relates!("site", "callee");
	ComptimeTraceKind kind = ComptimeTraceKind.call; /// Whether this frame is a comptime call or specialization.
}

/// Named attribute identifier entry created by `std.attributes.id_of_name` (`AT-Id`).
struct NamedAttributeId {
	doir.core.strings.StringId name; /// Interned attribute name.
	ulong id; /// Assigned unique positive attribute id.
}

/// One memoized local type instantiated inside a generic function specialization (`TF-Local`, `TF-Memo`).
struct LocalTypeMemo {
	ecrs.registry.EntityId templateType = ecrs.registry.invalidEntity; /// Local struct, union, or function type entity inside the enclosing function body.
	ecrs.registry.EntityId instance = ecrs.registry.invalidEntity; /// Specialized clone entity.
	ecrs.registry.EntityId origin = ecrs.registry.invalidEntity; /// Declaration site that created `instance`, demanded on memo hits so `T-Split` dependency tracking sees target-dependent formers.
	uint targetSensitivity = TargetSensitivity.none; /// Target sensitivity observed while computing `instance` (`T-Split`, `TF-Memo`).
	fp.dynarray.DynamicArray!(doir.core.components.semantics.Comptime) arguments; /// Enclosing specialization arguments forming the memo key; owned.
}

/// One distinct call user of a target binding and how many operand slots (callee plus arguments) reference it (`IR-Build`).
struct UseEntry {
	ecrs.registry.EntityId user = ecrs.registry.invalidEntity; /// Call entity using the target binding.
	uint count = 0; /// Multiplicity of operand references from `user`.
}

/// Per-entity list of distinct call users (`IR-Build`).
struct UseList {
	fp.dynarray.DynamicArray!UseEntry items; /// Owned list of distinct call users.
}

/// Lazy-built incremental value def-use index synchronized against `libECRS` component generations (`IR-Build`).
struct UseIndex {
	fp.dynarray.DynamicArray!UseList lists; /// Per-entity use lists indexed by `EntityId`.
	size_t syncedCallGen = 0; /// Last `Call` component generation reflected in `lists`.
	size_t syncedInputsGen = 0; /// Last `FunctionInputs` component generation reflected in `lists`.
	size_t syncedParentGen = 0; /// Last `Parent` component generation reflected in `lists`.
	size_t syncedEntityCount = 0; /// Last live entity count reflected in `lists`.
	bool valid = false; /// True while `lists` matches the active store state.
}

/// One entity's question states inside a scoped `QueryStateFrame`.
struct QueryStateEntry {
	ecrs.registry.EntityId entity = ecrs.registry.invalidEntity; /// Tracked entity id.
	State[questionCount] states; /// Per-question states for `entity`.
}

/// Scoped sparse state overlay for per-declaration query isolation without allocating a dense `states` array per query.
struct QueryStateFrame {
	QueryStateEntry[16] inlineEntries; /// Stack-resident fast path avoiding heap allocation for typical queries.
	size_t inlineCount = 0; /// Active count in `inlineEntries`.
	fp.dynarray.DynamicArray!QueryStateEntry overflow; /// Spillover entries beyond `inlineEntries.length`; owned.
}

/// Releases heap storage owned by `frame` and resets it to empty.
///
/// Params:
///   frame = Query state frame to free.
///
/// Examples:
/// ---
/// QueryStateFrame frame;
/// free(frame);
/// assert(frame.inlineCount == 0);
/// ---
void free(ref QueryStateFrame frame) {
	fp.dynarray.free(frame.overflow);
	frame.inlineCount = 0;
}

/// Copies `source` into `destination`, returning false on allocation refusal.
///
/// Params:
///   destination = Destination query state frame (emptied on refusal).
///   source = Source query state frame to copy.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// QueryStateFrame sourceFrame, copiedFrame;
/// scope(exit) free(sourceFrame);
/// scope(exit) free(copiedFrame);
/// assert(copyQueryStates(copiedFrame, sourceFrame));
/// assert(copiedFrame.inlineCount == 0);
/// ---
bool copyQueryStates(ref QueryStateFrame destination, ref const QueryStateFrame source) {
	destination.inlineCount = source.inlineCount;
	foreach (index; 0 .. source.inlineCount)
		destination.inlineEntries[index] = source.inlineEntries[index];
	const extra = fp.dynarray.slice(source.overflow);
	if (extra.length == 0) return true;
	if (!fp.dynarray.reserve(destination.overflow, extra.length)) {
		free(destination);
		return false;
	}
	foreach (ref entry; extra) {
		if (!fp.dynarray.pushBack(destination.overflow, entry)) {
			free(destination);
			return false;
		}
	}
	return true;
}

/// The evaluation of a store's declarations.
/// `strings` names declarations in messages, and `positions` orders a cycle's report from its lexically first member; either may be null, which describes entities by id and orders them by id.
struct Evaluation {
	ecrs.context.Context* store; /// The store being evaluated.
	doir.core.strings.Strings* strings = null; /// The store's interned names.
	doir.core.positions.Positions* positions = null; /// The order keys of its declarations' `LexicalPosition`s.
	size_t chainLimit = doir.core.limits.maxChain; /// How long a chain of answers may grow (`IL-Chain`); tests lower it.
	fp.dynarray.DynamicArray!Frame stack; /// The questions being answered, the latest last; an owned fp dynarray.
	fp.dynarray.DynamicArray!State states; /// Each question's state, at `entity * questionCount + question`; an owned fp dynarray, unasked past its end.
	QueryStateFrame* activeQueryStates = null; /// Optional scoped sparse overlay replacing dense `states` during one `doir.semantics.Evaluate` query; borrowed.
	fp.dynarray.DynamicArray!CachedLayout layouts; /// Memoized aggregate layouts at `doir.core.positions.end`, indexed by `EntityId`.
	fp.dynarray.DynamicArray!(doir.core.diagnostics.Diagnostic) diagnostics; /// What the evaluation reported, in the order it found it; owned.
	fp.dynarray.DynamicArray!File files; /// The files evaluated, each root with its path and text; owned, `addFile` adds one.
	fp.dynarray.DynamicArray!ImportedModule imports; /// Finished imported modules cached once per `(path, level)` (`I-Import`, `L-Tower`); owned.
	fp.dynarray.DynamicArray!ActiveImport importing; /// Active imports currently being evaluated, for cross-file `Q-Cycle` detection; owned.
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) levels; /// The roots of the build's levels, the program's first and the builtin block's last (`R-Unqual`, `L-Tower`); owned, `addLevel` adds one.
	fp.dynarray.DynamicArray!ulong below; /// Which levels each level sees beneath it, a bit per level index (`setBelow`); owned, and empty while every level sees all those after it.
	ReadFile readFile = &fp.io.readFile; /// How a paste reads its file.
	ulong steps; /// The calls the fold being run has made (`IL-Steps`).
	size_t freshUniques; /// How many fresh discriminators `doir.core.types.freshUnique` has handed out (`M-Distinct`).
	string pendingReason; /// Why `pendingAt`'s question could not be answered.
	ecrs.registry.EntityId pendingAt = ecrs.registry.invalidEntity; /// The first entity a question about could not be answered here, such as one needing a comptime host (`roadmap.md` Phase 7), or `invalidEntity`.
	doir.core.strings.StringId selfId = doir.core.strings.unnamed; /// Cached `StringId` for `"self"`.
	doir.core.strings.StringId stdImportId = doir.core.strings.unnamed; /// Cached `StringId` for `"std.import"`.
	bool refused; /// Whether an allocation was refused, so some answer may be missing without a diagnostic.
	doir.core.profile.Profile profile = doir.core.profile.Profile.core; /// Which profile evaluates (`P-Core`, `P-Full`).
	ecrs.registry.EntityId program = ecrs.registry.invalidEntity; /// The root whose top-level runtime calls are code to lower (`L-Entry`), or `invalidEntity`, leaving them pending.
	doir.core.host.Hook builtinHook = null; /// Folds a bodyless `compiler` builtin the core does not, such as the full profile's output builtins (`H-Boot`); null folds none.
	void* builtinContext = null; /// What `builtinHook` works on, borrowed from whoever set it.
	doir.core.host.Hook comptimeHook = null; /// Runs a call of a function whose body the core cannot fold, on a comptime host (`C-Interpret`, `roadmap.md` Phase 7d); null leaves it pending.
	void* comptimeContext = null; /// Borrowed context forwarded to `comptimeHook`, or null.
	WriteLog* writes = null; /// Where the components written go, or null when the core owns what it writes.
	DemandHooks demand; /// Unified demand-hook table (`WaterfallDemand` when null; `QueryDemand` in `DOIR`).
	TypeHook typeHook = null; /// Resolves a formal type parameter during specialized folding, or null.
	void* typeContext = null; /// What `typeHook` works on, borrowed.
	TypeHook bindingTypeHook = null; /// Resolves a local/runtime binding's concrete specialized type during `compiles` probing, or null.
	void* bindingTypeContext = null; /// What `bindingTypeHook` works on, borrowed.
	ImportHook importHook = null; /// Optional loader/cache hook for `std.import`, or null to load and evaluate files directly in the core.
	void* importContext = null; /// Borrowed context forwarded to `importHook`, or null.
	ecrs.registry.EntityId logOwner = ecrs.registry.invalidEntity; /// The owner of the effect-log entries written, in place of the declaration that writes them, or `invalidEntity`.
	bool disableLoweringProvenance = false; /// When true (`compiler.disable_lowering_provenance()`), lowering skips `LoweredFrom` components and releases detached lowered IR after encoding.
	fp.dynarray.DynamicArray!NamedAttributeId namedAttributeIds; /// Unique ids assigned by `std.attributes.id_of_name`; owned.
	fp.dynarray.DynamicArray!LocalTypeMemo localTypeMemos; /// Memoized local aggregate and function types per specialization (`TF-Local`, `TF-Memo`); owned.
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) inlinedCalls; /// Stack of call entities currently being inlined (`meta.call_being_inlined`); owned.
	ulong nextAttributeId = doir.core.components.types.firstUserAttributeId; /// Next free auto-assigned user attribute id (`1..63` reserved for pinned core attributes, `AT-Core`).
	doir.core.std.memory.ComptimeMemory comptimeMemory; /// Checked comptime memory shared across folding and comptime host execution; owned.
	doir.core.std.memory.ComptimeMemory* activeComptimeMemory = null; /// Borrowed override when a comptime runner supplies a scoped `ComptimeMemory`, or null to use `comptimeMemory`.
	bool loweringRuntime = false; /// True while lowering runtime code, so `std.is_comptime_evaluation` returns false (`C-Stage`).
	void* loadedModules = null; /// Opaque registry of loaded `.bin.doir` modules backing `LazyBody` hydration; owned via `freeLoadedModules`.
	FreeModulesHook freeLoadedModules = null; /// Destructor releasing `loadedModules` on `free`.
	HydrateBodyHook hydrateBodyHook = null; /// Demand hydrator invoked by `ensureBodyHydrated` for `LazyBody` entities.
	size_t hydratedBodiesCount = 0; /// Count of Tier 2 bodies hydrated during this evaluation (for instrumentation/tests).
	size_t hydratedModulesCount = 0; /// Count of `.bin.doir` modules loaded into this evaluation.
	size_t storeMutations = 0; /// Count of store mutations made by IR-rewriting hooks (`std.meta.builder.*`), used by `until_stable`.
	ecrs.registry.EntityId rewriteRoot = ecrs.registry.invalidEntity; /// Active level root permitted to be rewritten during an `L-Lower` pass, or `invalidEntity` outside lowering.
	bool readOnlyIr = false; /// When true (during `L-Sema` checks), all `std.meta.builder.*` mutations are rejected with `M-Freeze`.
	uint targetSensitivity = TargetSensitivity.none; /// Bitmask of `TargetSensitivity` reads observed while evaluating the current module.
	ecrs.registry.EntityId sensitivitySite = ecrs.registry.invalidEntity; /// First entity where a target-specific comptime read was observed, for `--strict-portable` diagnostics.
	ulong targetFingerprint = 0; /// Deterministic 64-bit hash of the active target's machine/OS/defines configuration.
	ulong targetPointerBits = size_t.sizeof * 8; /// Active target pointer width in bits (`H-Target`: 32 for 32-bit targets, 64 for 64-bit targets).
	uint activeTarget = 0; /// Zero-based active target index for target-keyed core ECRS components (`T-Split`).
	ReadFileHook readFileHook = null; /// Optional stateful file reader invoked before `readFile` (e.g. LSP open-document shadowing).
	void* readFileContext = null; /// Borrowed context passed to `readFileHook`, or null.
	ExternalSymbolHook externalHook = null; /// Optional predicate recognizing embedder-supplied external host functions (`I-Extern`, `L-Embed`).
	void* externalContext = null; /// Borrowed context passed to `externalHook`, or null.
	ParsePegCstHook parsePegCstHook = null; /// Optional `P-Full` callback powering `compiler.builder.parse_peg_cst` (`I-Language`).
	void* parsePegCstContext = null; /// Borrowed context passed to `parsePegCstHook`, or null.
	bool checkTerminators = false; /// When true, executable blocks must end with a `Flags.Terminator` or `Flags.Tail` call (`WF-Term`).
	bool requireEntryTerminator = false; /// When true alongside `checkTerminators`, `program`'s root block must also end with a terminator (`L-Entry`).
	bool poisoned = false; /// Set whenever any binding carries `compiler.error_type`, refusing final codegen (`S-Error`).
	bool verifyPasses = false; /// When true (`--verify-passes`), structural `IR-Invariants` and `T-Legal` checks run after passes.
	bool traceComptime = false; /// When true (`--trace-comptime`), error diagnostics include the active comptime and specialization call stack.
	uint nameIndexEpoch = 0; /// Monotonic epoch bumped whenever `std.import`, `paste`, or `ir_builder` invalidates a block's `NameIndex` mid-revision.
	fp.dynarray.DynamicArray!ComptimeTraceFrame comptimeTrace; /// Active comptime/specialization frames when `traceComptime` is true; owned.
	UseIndex useIndex; /// Lazy-built incremental value def-use index (`IR-Build`); owned.
}

/// Reads `path` through `evaluation.readFileHook` when installed, falling back to `evaluation.readFile`.
///
/// Params:
///   evaluation = Evaluation providing file reading hooks.
///   path = File path to read.
///
/// Returns: Owned file contents string, or empty `Nullable` if unreadable.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = Evaluation(&store);
/// scope(exit) free(evaluation);
/// assert(readSourceFile(evaluation, "nonexistent_for_doctest.doir").isNull);
/// ---
std.typecons.Nullable!(fp.string.String) readSourceFile(ref const Evaluation evaluation, const(char)[] path) @trusted {
	if (evaluation.readFileHook !is null)
		return evaluation.readFileHook(cast(void*) evaluation.readFileContext, path);
	return evaluation.readFile(path);
}

/// Frees what `evaluation` owns, its diagnostics included.
///
/// Params:
///   evaluation = The evaluation state.
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = Evaluation(&store);
/// free(evaluation);
/// assert(evaluation.states.isNull);
/// ---
void free(ref Evaluation evaluation) {
	if (evaluation.loadedModules !is null && evaluation.freeLoadedModules !is null)
		evaluation.freeLoadedModules(evaluation.loadedModules);
	evaluation.loadedModules = null;
	evaluation.freeLoadedModules = null;
	evaluation.hydrateBodyHook = null;
	fp.dynarray.free(evaluation.files);
	fp.dynarray.free(evaluation.imports);
	fp.dynarray.free(evaluation.importing);
	fp.dynarray.free(evaluation.levels);
	fp.dynarray.free(evaluation.below);
	fp.dynarray.free(evaluation.stack);
	fp.dynarray.free(evaluation.states);
	fp.dynarray.free(evaluation.layouts);
	fp.dynarray.free(evaluation.diagnostics);
	fp.dynarray.free(evaluation.namedAttributeIds);
	clearLocalTypeMemos(evaluation);
	fp.dynarray.free(evaluation.inlinedCalls);
	fp.dynarray.free(evaluation.comptimeTrace);
	foreach (ref list; fp.dynarray.slice(evaluation.useIndex.lists))
		fp.dynarray.free(list.items);
	fp.dynarray.free(evaluation.useIndex.lists);
	evaluation.useIndex = UseIndex.init;
	doir.core.std.memory.free(evaluation.comptimeMemory);
}

/// Releases every memoized local and user type-former entry in `evaluation.localTypeMemos` (`TF-Memo`, `T-Split`).
///
/// Params:
///   evaluation = Evaluation state whose memo table should be cleared.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = Evaluation(&store);
/// scope(exit) free(evaluation);
/// clearLocalTypeMemos(evaluation);
/// assert(evaluation.localTypeMemos.isNull);
/// ---
void clearLocalTypeMemos(ref Evaluation evaluation) {
	foreach (ref memo; fp.dynarray.slice(evaluation.localTypeMemos))
		fp.dynarray.free(memo.arguments);
	fp.dynarray.free(evaluation.localTypeMemos);
}

/// Records that evaluating `site` depended on target-specific comptime state (`TargetSensitivity`).
///
/// Params:
///   evaluation = Active evaluation state.
///   bits = One or more `TargetSensitivity` bit flags.
///   site = Entity where the target-specific read occurred.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = Evaluation(&store);
/// scope(exit) free(evaluation);
/// immutable site = ecrs.context.addEntity(store);
/// recordTargetSensitivity(evaluation, TargetSensitivity.machineNamespace, site);
/// assert(evaluation.targetSensitivity == TargetSensitivity.machineNamespace);
/// assert(evaluation.sensitivitySite == site);
/// ---
void recordTargetSensitivity(ref Evaluation evaluation, uint bits, ecrs.registry.EntityId site) {
	if (bits == TargetSensitivity.none) return;
	if (evaluation.sensitivitySite == ecrs.registry.invalidEntity && site != ecrs.registry.invalidEntity)
		evaluation.sensitivitySite = site;
	evaluation.targetSensitivity |= bits;
}

/// Returns whether `entity` is a defined function with either an already-loaded `Block` or a lazy `.bin.doir` Tier 2 body.
///
/// Params:
///   store = Entity store.
///   entity = Candidate function entity.
///
/// Returns: True if `entity` owns a `Block` or `LazyBody`.
///
/// Examples:
/// ---
/// static import doir.core.components.semantics;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable entity = ecrs.context.addEntity(store);
/// assert(!hasBody(store, entity));
/// cast(void) ecrs.context.addComponent!(doir.core.components.semantics.LazyBody)(store, entity);
/// assert(hasBody(store, entity));
/// ---
bool hasBody(ref const ecrs.context.Context store, ecrs.registry.EntityId entity) {
	return ecrs.context.hasComponent!(doir.core.components.ast.Block)(store, entity)
		|| ecrs.context.hasComponent!(doir.core.components.semantics.LazyBody)(store, entity);
}

/// Ensures that `entity`'s Tier 2 body is spliced into `evaluation.store` if it carries `LazyBody`.
/// Returns immediately with `true` when `entity` is not lazy.
///
/// Params:
///   evaluation = Active evaluation state.
///   entity = Function entity whose body is about to be inspected, folded, or lowered.
///
/// Returns: True if the body is available (or `entity` was not lazy), false if hydration failed.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = Evaluation(&store);
/// scope(exit) free(evaluation);
/// assert(ensureBodyHydrated(evaluation, ecrs.context.addEntity(store)));
/// ---
bool ensureBodyHydrated(ref Evaluation evaluation, ecrs.registry.EntityId entity) {
	if (entity == ecrs.registry.invalidEntity || evaluation.store is null) return true;
	if (!ecrs.context.hasComponent!(doir.core.components.semantics.LazyBody)(*evaluation.store, entity)) return true;
	if (evaluation.hydrateBodyHook is null) return false;
	return evaluation.hydrateBodyHook(evaluation, entity);
}

/// Marks `entity` as already answered for `Question.value` and `Question.resolution` (used after splicing pre-evaluated `.bin.doir` entities).
/// Returns false on allocation refusal, setting `evaluation.refused`.
///
/// Params:
///   evaluation = Active evaluation state.
///   entity = Pre-evaluated entity id.
///
/// Returns: True on success, false on allocation refusal.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = Evaluation(&store);
/// scope(exit) free(evaluation);
/// immutable entity = ecrs.context.addEntity(store);
/// assert(markAnswered(evaluation, entity));
/// assert(stateOf(evaluation, entity, Question.value) == State.answered);
/// ---
bool markAnswered(ref Evaluation evaluation, ecrs.registry.EntityId entity) {
	immutable needed = cast(size_t) entity * questionCount + questionCount;
	immutable previous = fp.dynarray.size(evaluation.states);
	if (needed > previous) {
		if (fp.dynarray.growToSize(evaluation.states, needed) is null) {
			evaluation.refused = true;
			return false;
		}
		fp.dynarray.slice(evaluation.states)[previous .. needed] = State.unasked;
	}
	immutable base = cast(size_t) entity * questionCount;
	evaluation.states[base + Question.value] = State.answered;
	immutable unresolvedAlias = evaluation.store !is null
		&& ecrs.context.hasComponent!(doir.core.components.ast.LookupAlias)(*evaluation.store, entity)
		&& !ecrs.context.hasComponent!(doir.core.components.ast.Alias)(*evaluation.store, entity);
	if (!unresolvedAlias)
		evaluation.states[base + Question.resolution] = State.answered;
	return true;
}

/// Returns the cached `StringId` of `"self"` in `evaluation.strings`, or `doir.core.strings.unnamed` if not interned.
///
/// Params:
///   evaluation = active evaluation
/// Returns: interned `StringId` for `"self"`, or `unnamed`.
///
/// Examples:
/// ---
/// static import doir.core.strings;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = Evaluation(&store);
/// assert(selfStringId(evaluation) == doir.core.strings.unnamed);
/// ---
doir.core.strings.StringId selfStringId(ref Evaluation evaluation) {
	if (evaluation.strings is null) return doir.core.strings.unnamed;
	if (evaluation.selfId == doir.core.strings.unnamed)
		evaluation.selfId = doir.core.strings.find(*evaluation.strings, "self");
	return evaluation.selfId;
}

/// Returns the cached `StringId` of `"std.import"` in `evaluation.strings`, or `doir.core.strings.unnamed` if not interned.
///
/// Params:
///   evaluation = active evaluation
/// Returns: interned `StringId` for `"std.import"`, or `unnamed`.
///
/// Examples:
/// ---
/// static import doir.core.strings;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = Evaluation(&store);
/// assert(stdImportStringId(evaluation) == doir.core.strings.unnamed);
/// ---
doir.core.strings.StringId stdImportStringId(ref Evaluation evaluation) {
	if (evaluation.strings is null) return doir.core.strings.unnamed;
	if (evaluation.stdImportId == doir.core.strings.unnamed)
		evaluation.stdImportId = doir.core.strings.find(*evaluation.strings, "std.import");
	return evaluation.stdImportId;
}


// --- files and levels --------------------------------------------------------

/// Adds the file parsed under `root`, read from `path`, taking ownership of `text`, an fp string.
/// Returns false on a refused allocation, leaving `text` the caller's.
///
/// Params:
///   evaluation = The evaluation state.
///   root = The file or block root entity id.
///   path = The file path.
///   text = The text slice.
///
/// Returns: True on success, or false on failure or allocation refusal.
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
bool addFile(ref Evaluation evaluation, ecrs.registry.EntityId root, const(char)[] path, fp.string.String text) {
	assert(root != ecrs.registry.invalidEntity, "a file added twice, or with no root");
	assert(fileOf(evaluation, root) is null, "a file added twice, or with no root");

	if (!fp.dynarray.reserve(evaluation.files, fp.dynarray.size(evaluation.files) + 1)) return false;
	auto copied = fp.string.clone(path);
	if (copied.isNull) return false;
	immutable pushed = fp.dynarray.pushBack(evaluation.files, File([root], copied.get, text));
	assert(pushed, "reserved file slot accepted the new file");
	return true;
}

/// The file parsed under `root`, or null if none was added.
///
/// Params:
///   evaluation = The evaluation state.
///   root = The file or block root entity id.
///
/// Returns: The computed result.
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = Evaluation(&store);
/// scope(exit) free(evaluation);
/// assert(fileOf(evaluation, ecrs.context.addEntity(store)) is null);
/// ---
const(File)* fileOf(ref const Evaluation evaluation, ecrs.registry.EntityId root) {
	foreach (ref file; fp.dynarray.slice(evaluation.files))
		if (file.root == root) return &file;
	return null;
}

/// Adds `root` as the next level down: add the program's root first and the builtin block's last (`L-Tower`).
/// Returns false on a refused allocation, leaving the levels as they were.
///
/// Params:
///   evaluation = The evaluation state.
///   root = The file or block root entity id.
///
/// Returns: True on success, or false on failure or allocation refusal.
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = Evaluation(&store);
/// scope(exit) free(evaluation);
/// immutable program = ecrs.context.addEntity(store), builtin = ecrs.context.addEntity(store);
/// assert(addLevel(evaluation, program));
/// assert(addLevel(evaluation, builtin));
/// assert(levelOf(evaluation, builtin) == 1);
/// ---
bool addLevel(ref Evaluation evaluation, ecrs.registry.EntityId root) {
	assert(root != ecrs.registry.invalidEntity, "a level added twice, or with no root");
	assert(levelOf(evaluation, root) == fp.pointer.notFound, "a level added twice, or with no root");

	return fp.dynarray.pushBack(evaluation.levels, root);
}

/// Where `root` is among the levels, 0 for the program's, or `fp.pointer.notFound` if it roots none.
///
/// Params:
///   evaluation = The evaluation state.
///   root = The file or block root entity id.
///
/// Returns: The computed numeric result.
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
size_t levelOf(ref const Evaluation evaluation, ecrs.registry.EntityId root) {
	foreach (i, level; fp.dynarray.slice(evaluation.levels))
		if (level == root) return i;
	foreach (ref imported; fp.dynarray.slice(evaluation.imports))
		if (imported.root == root) return imported.level;
	return fp.pointer.notFound;
}

/// How many levels a tower set by `setBelow` may have: each level's set is one word.
enum size_t maxTowerLevels = 64;

/// Makes level `level` see beneath it exactly the levels whose bits `mask` sets, bit `j` for the level at index `j` (`L-Tower`, `R-Unqual`): a tower that is a DAG rather than a chain, as DOIR's scan finds one (`L-Scan`).
/// Until it is called a level sees every level added after it, as the core profile's chain does.
/// Returns false on a refused allocation, leaving the sets as they were.
///
/// Params:
///   evaluation = The evaluation state, its levels added.
///   level = The index of the level, below `maxTowerLevels`.
///   mask = The levels it sees, each after it.
///
/// Returns: True on success, or false on allocation refusal.
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = Evaluation(&store);
/// scope(exit) free(evaluation);
/// foreach (i; 0 .. 3) assert(addLevel(evaluation, ecrs.context.addEntity(store)));
/// assert(sees(evaluation, 0, 1));
/// assert(setBelow(evaluation, 0, 1UL << 2));
/// assert(!sees(evaluation, 0, 1));
/// assert(sees(evaluation, 0, 2));
/// ---
bool setBelow(ref Evaluation evaluation, size_t level, ulong mask) {
	immutable count = fp.dynarray.size(evaluation.levels);
	assert(count <= maxTowerLevels, "a tower of more levels than one word holds");
	assert(level < count, "setting what a level that was never added sees");
	assert((mask & ((2UL << level) - 1)) == 0, "a level sees only levels after it");

	if (fp.dynarray.size(evaluation.below) < count) {
		immutable old = fp.dynarray.size(evaluation.below);
		if (fp.dynarray.resize(evaluation.below, count) is null) return false;
		foreach (i; old .. count) evaluation.below[i] = ~((2UL << i) - 1);
	}
	evaluation.below[level] = mask;
	return true;
}

/// Whether level `from` sees level `to` beneath it (`R-Unqual`): `to` comes after it, and `setBelow` left it in its set.
///
/// Params:
///   evaluation = The evaluation state.
///   from = The index of the level looking down.
///   to = The index of a level after it.
///
/// Returns: True if names at `to`'s root are visible from `from`.
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = Evaluation(&store);
/// scope(exit) free(evaluation);
/// foreach (i; 0 .. 2) assert(addLevel(evaluation, ecrs.context.addEntity(store)));
/// assert(sees(evaluation, 0, 1));
/// assert(!sees(evaluation, 1, 0));
/// ---
bool sees(ref const Evaluation evaluation, size_t from, size_t to) {
	if (to <= from) return false;
	if (from >= fp.dynarray.size(evaluation.below)) return true;
	return to < 64 && (evaluation.below[from] & (1UL << to)) != 0;
}


// --- state -------------------------------------------------------------------

/// The state of `question` about `e`.
///
/// Params:
///   evaluation = The evaluation state.
///   entity = The target entity id.
///   question = Which evaluation question is being asked.
///
/// Returns: The computed result.
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = Evaluation(&store);
/// scope(exit) free(evaluation);
/// assert(stateOf(evaluation, ecrs.context.addEntity(store), Question.layout) == State.unasked);
/// ---
State stateOf(ref const Evaluation evaluation, ecrs.registry.EntityId entity, Question question) {
	assert(entity != ecrs.registry.invalidEntity, "the state of no entity");
	if (evaluation.activeQueryStates !is null)
		return queryStateOf(*evaluation.activeQueryStates, entity, question);
	return persistentStateOf(evaluation, entity, question);
}

/// Returns the persistent dense state of `question` about `entity` in `evaluation.states`, ignoring any scoped `activeQueryStates` overlay.
///
/// Params:
///   evaluation = The evaluation state.
///   entity = Target entity id.
///   question = Question kind to query.
///
/// Returns: Recorded persistent state, or `State.unasked`.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = Evaluation(&store);
/// scope(exit) free(evaluation);
/// immutable entity = ecrs.context.addEntity(store);
/// assert(markAnswered(evaluation, entity));
/// assert(persistentStateOf(evaluation, entity, Question.value) == State.answered);
/// ---
State persistentStateOf(ref const Evaluation evaluation, ecrs.registry.EntityId entity, Question question) {
	assert(entity != ecrs.registry.invalidEntity, "the state of no entity");
	immutable i = cast(size_t) entity * questionCount + question;
	return i < fp.dynarray.size(evaluation.states) ? evaluation.states[i] : State.unasked;
}

private State queryStateOf(ref const QueryStateFrame frame, ecrs.registry.EntityId entity, Question question) {
	foreach (index; 0 .. frame.inlineCount)
		if (frame.inlineEntries[index].entity == entity) return frame.inlineEntries[index].states[question];
	foreach (ref entry; fp.dynarray.slice(frame.overflow))
		if (entry.entity == entity) return entry.states[question];
	return State.unasked;
}

private bool setQueryState(ref QueryStateFrame frame, ecrs.registry.EntityId entity, Question question, State state) {
	foreach (index; 0 .. frame.inlineCount) {
		if (frame.inlineEntries[index].entity == entity) {
			frame.inlineEntries[index].states[question] = state;
			return true;
		}
	}
	foreach (ref entry; fp.dynarray.slice(frame.overflow)) {
		if (entry.entity == entity) {
			entry.states[question] = state;
			return true;
		}
	}
	QueryStateEntry fresh;
	fresh.entity = entity;
	fresh.states[question] = state;
	if (frame.inlineCount < frame.inlineEntries.length) {
		frame.inlineEntries[frame.inlineCount++] = fresh;
		return true;
	}
	return fp.dynarray.pushBack(frame.overflow, fresh);
}

// Sets the state of `question` about `e`; false on a refused allocation, leaving the states as they were.
private bool setState(ref Evaluation evaluation, ecrs.registry.EntityId entity, Question question, State state) {
	if (evaluation.activeQueryStates !is null)
		return setQueryState(*evaluation.activeQueryStates, entity, question, state);
	immutable i = cast(size_t) entity * questionCount + question;
	immutable had = fp.dynarray.size(evaluation.states);
	if (i >= had) {
		// Growth leaves the new elements as the allocator gave them.
		if (!fp.dynarray.growToSize(evaluation.states, (cast(size_t) entity + 1) * questionCount)) return false;
		fp.dynarray.slice(evaluation.states)[had .. $] = State.unasked;
	}
	evaluation.states[i] = state;
	return true;
}

/// Checks `evaluation`'s invariants: every frame on the stack is running, no question is on it twice, the stack is within `chainLimit`, and every running question is on the stack.
/// Returns false on the first one broken, for an `assert`.
///
/// Params:
///   evaluation = The evaluation state.
///
/// Returns: True on success, or false on failure or allocation refusal.
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = Evaluation(&store);
/// scope(exit) free(evaluation);
/// assert(validateInvariants(evaluation));
/// ---
bool validateInvariants(ref const Evaluation evaluation) {
	auto stack = fp.dynarray.slice(evaluation.stack);
	if (stack.length > evaluation.chainLimit) return false;
	foreach (i, frame; stack) {
		if (stateOf(evaluation, frame.entity, frame.question) != State.running) return false;
		foreach (other; stack[0 .. i])
			if (other.entity == frame.entity && other.question == frame.question) return false;
	}
	size_t running = 0;
	if (evaluation.activeQueryStates !is null) {
		const frame = evaluation.activeQueryStates;
		foreach (index; 0 .. frame.inlineCount)
			foreach (state; frame.inlineEntries[index].states) running += state == State.running;
		foreach (ref entry; fp.dynarray.slice(frame.overflow))
			foreach (state; entry.states) running += state == State.running;
	} else {
		foreach (state; fp.dynarray.slice(evaluation.states)) running += state == State.running;
	}
	return running == stack.length;
}


// --- reads -------------------------------------------------------------------

/// Records that the running entry point read `e`, into `log` unless it is null.
/// Returns false on a refused allocation, setting `evaluation.refused` and leaving `log` as it was.
///
/// Params:
///   evaluation = The evaluation state.
///   log = Optional read log for dependency tracking, or null.
///   entity = The target entity id.
///
/// Returns: True on success, or false on failure or allocation refusal.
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
/// assert(read(evaluation, &log, 3));
/// assert(read(evaluation, null, 4));
/// assert(log.entities[0] == 3);
/// assert(fp.dynarray.size(log.entities) == 1);
/// ---
bool read(ref Evaluation evaluation, ReadLog* log, ecrs.registry.EntityId entity) {
	assert(entity != ecrs.registry.invalidEntity, "reading no entity");
	if (log is null || fp.dynarray.pushBack(log.entities, entity)) return true;
	evaluation.refused = true;
	return false;
}


// --- writing -----------------------------------------------------------------

/// Removes a whole component `component` from `entity`, the `StripFunction` of a component one writer owns.
///
/// Params:
///   store = The store.
///   entity = The entity written.
///   component = Its libECRS component id.
///   owner = The writer, unused: the whole component is its.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable entity = ecrs.context.addEntity(store);
/// *ecrs.context.addComponent!int(store, entity) = 1;
/// stripWhole(store, entity, ecrs.registry.componentId!int(), ecrs.registry.invalidEntity);
/// assert(!ecrs.context.hasComponent!int(store, entity));
/// ---
void stripWhole(ref ecrs.context.Context store, ecrs.registry.EntityId entity, size_t component, ecrs.registry.EntityId owner) {
	cast(void) owner;
	if (ecrs.context.hasComponent(store, entity, component)) cast(void) ecrs.context.removeComponent(store, entity, component); // outside a transaction removal cannot fail
}

/// Removes component `component` from `entity` only while it still carries `Guard`, so a re-run after an edit that replaced a lookup with a parser-owned component keeps the new component.
///
/// Params:
///   Guard = The parser lookup component that marks this component as query-written.
///   store = The store.
///   entity = The entity written.
///   component = Its libECRS component id.
///   owner = The writer, unused.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable entity = ecrs.context.addEntity(store);
/// *ecrs.context.addComponent!int(store, entity) = 1;
/// stripWhenHas!long(store, entity, ecrs.registry.componentId!int(), ecrs.registry.invalidEntity);
/// assert(ecrs.context.hasComponent!int(store, entity));
/// *ecrs.context.addComponent!long(store, entity) = 2;
/// stripWhenHas!long(store, entity, ecrs.registry.componentId!int(), ecrs.registry.invalidEntity);
/// assert(!ecrs.context.hasComponent!int(store, entity));
/// ---
void stripWhenHas(Guard)(ref ecrs.context.Context store, ecrs.registry.EntityId entity, size_t component, ecrs.registry.EntityId owner) {
	cast(void) owner;
	if (ecrs.context.hasComponent!Guard(store, entity) && ecrs.context.hasComponent(store, entity, component))
		cast(void) ecrs.context.removeComponent(store, entity, component); // outside a transaction removal cannot fail
}

/// Hashes a whole component `C` on `entity`, the `HashFunction` of a component one writer owns; 0 if it has none.
///
/// Params:
///   C = The component type.
///   store = The store.
///   entity = The entity written.
///   component = Its libECRS component id, which is `C`'s.
///   owner = The writer, unused.
///
/// Returns: The hash.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable entity = ecrs.context.addEntity(store);
/// assert(hashWhole!int(store, entity, ecrs.registry.componentId!int(), ecrs.registry.invalidEntity) == 0);
/// ---
size_t hashWhole(C)(ref const ecrs.context.Context store, ecrs.registry.EntityId entity, size_t component, ecrs.registry.EntityId owner) {
	cast(void) owner;
	assert(component == ecrs.registry.componentId!C(), "hashing a component as another");
	const found = ecrs.context.findComponent!C(store, entity);
	return found is null ? 0 : fp.lifecycle.contentHash(*found);
}

// wrapper: every write site but a log's records a whole component, so this names that case once
/// Records that the evaluation wrote component `C` on `entity`, whole, for a caller that owns its writes (`writes`); a no-op when it has none.
/// Returns false on a refused allocation, which sets `refused`.
///
/// Params:
///   C = The component type.
///   evaluation = The evaluation state.
///   entity = The entity written.
///
/// Returns: True on success, or false on allocation refusal.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import fp.dynarray;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = Evaluation(&store);
/// scope(exit) free(evaluation);
/// WriteLog log;
/// scope(exit) free(log);
/// evaluation.writes = &log;
/// assert(wrote!int(evaluation, ecrs.context.addEntity(store)));
/// assert(fp.dynarray.size(log.items) == 1);
/// ---
bool wrote(C)(ref Evaluation evaluation, ecrs.registry.EntityId entity) {
	return wroteWith(evaluation, entity, ecrs.registry.componentId!C(), &stripWhole, &hashWhole!C);
}

// wrapper: records a component the parser can also write, guarded by the lookup component it resolved
/// Records that the evaluation wrote component `C` on `entity`, stripped on re-run only while `entity` still holds `Guard` (`stripWhenHas`).
/// Returns false on a refused allocation, which sets `refused`.
///
/// Params:
///   C = The component type.
///   Guard = The parser lookup component guarding removal.
///   evaluation = The evaluation state.
///   entity = The entity written.
///
/// Returns: True on success, or false on allocation refusal.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import fp.dynarray;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = Evaluation(&store);
/// scope(exit) free(evaluation);
/// WriteLog log;
/// scope(exit) free(log);
/// evaluation.writes = &log;
/// assert(wroteWhen!(int, long)(evaluation, ecrs.context.addEntity(store)));
/// assert(fp.dynarray.size(log.items) == 1);
/// ---
bool wroteWhen(C, Guard)(ref Evaluation evaluation, ecrs.registry.EntityId entity) {
	return wroteWith(evaluation, entity, ecrs.registry.componentId!C(), &stripWhenHas!Guard, &hashWhole!C);
}

/// Records that the evaluation wrote to component `component` on `entity`, stripped and hashed by `strip` and `hash`, as a log's entries are; a no-op without `writes`.
/// Returns false on a refused allocation, which sets `refused`.
///
/// Params:
///   evaluation = The evaluation state.
///   entity = The entity written.
///   component = Its libECRS component id.
///   strip = Removes what this writer wrote.
///   hash = Hashes what this writer wrote.
///
/// Returns: True on success, or false on allocation refusal.
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = Evaluation(&store);
/// scope(exit) free(evaluation);
/// assert(wroteWith(evaluation, ecrs.context.addEntity(store), 0, &stripWhole, &hashWhole!int));
/// ---
bool wroteWith(ref Evaluation evaluation, ecrs.registry.EntityId entity, size_t component, StripFunction strip, HashFunction hash) {
	assert(entity != ecrs.registry.invalidEntity, "writing to no entity");
	if (evaluation.writes is null) return true;
	foreach (ref item; fp.dynarray.slice(evaluation.writes.items))
		if (item.entity == entity && item.component == component) return true;
	if (fp.dynarray.pushBack(evaluation.writes.items, Written([entity], component, strip, hash))) return true;
	evaluation.refused = true;
	return false;
}

/// Creates an entity the evaluation makes while evaluating, derived from `origin`: through `demand.createEntity` when a caller owns what it creates, else in the store.
/// Returns `invalidEntity` on a refused allocation, which sets `refused`.
///
/// Params:
///   evaluation = The evaluation state.
///   origin = The entity it is derived from, such as the call that constructed it.
///
/// Returns: The new entity.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = Evaluation(&store);
/// scope(exit) free(evaluation);
/// assert(createEntity(evaluation, ecrs.registry.invalidEntity) != ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId createEntity(ref Evaluation evaluation, ecrs.registry.EntityId origin) {
	immutable made = evaluation.demand.createEntity is null ? ecrs.context.addEntity(*evaluation.store) : evaluation.demand.createEntity(evaluation.demand.context, origin);
	if (made == ecrs.registry.invalidEntity) evaluation.refused = true;
	return made;
}

/// Records an entity read through `evaluation.demand.recordRead` when active (`Q-Library`).
///
/// Params:
///   evaluation = The evaluation state.
///   entity = Entity inspected by a memoized query.
///
/// Returns: True on success, false on allocation refusal (which sets `evaluation.refused`).
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = Evaluation(&store);
/// scope(exit) free(evaluation);
/// assert(recordRead(evaluation, ecrs.registry.invalidEntity));
/// ---
bool recordRead(ref Evaluation evaluation, ecrs.registry.EntityId entity) {
	if (evaluation.demand.recordRead is null || entity == ecrs.registry.invalidEntity) return true;
	if (!evaluation.demand.recordRead(evaluation.demand.context, entity)) {
		evaluation.refused = true;
		return false;
	}
	return true;
}


// --- reporting ---------------------------------------------------------------

/// Pushes one active comptime call or specialization frame onto `evaluation.comptimeTrace` when `evaluation.traceComptime` is enabled.
///
/// Params:
///   evaluation = Active evaluation state.
///   site = Call-site or specialization entity to annotate on failure.
///   callee = Function entity being folded, executed, or specialized.
///   kind = Whether the frame is a comptime call or specialization expansion.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import fp.dynarray;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = Evaluation(&store);
/// scope(exit) free(evaluation);
/// evaluation.traceComptime = true;
/// immutable site = ecrs.context.addEntity(store);
/// immutable callee = ecrs.context.addEntity(store);
/// pushComptimeTrace(evaluation, site, callee);
/// assert(fp.dynarray.size(evaluation.comptimeTrace) == 1);
/// popComptimeTrace(evaluation);
/// assert(fp.dynarray.size(evaluation.comptimeTrace) == 0);
/// ---
void pushComptimeTrace(ref Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId callee, ComptimeTraceKind kind = ComptimeTraceKind.call) {
	if (!evaluation.traceComptime) return;
	if (!fp.dynarray.pushBack(evaluation.comptimeTrace, ComptimeTraceFrame([site, callee], kind)))
		evaluation.refused = true;
}

/// Pops the most recent frame from `evaluation.comptimeTrace` when `evaluation.traceComptime` is enabled.
///
/// Params:
///   evaluation = Active evaluation state.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import fp.dynarray;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = Evaluation(&store);
/// scope(exit) free(evaluation);
/// evaluation.traceComptime = true;
/// pushComptimeTrace(evaluation, ecrs.context.addEntity(store), ecrs.context.addEntity(store));
/// popComptimeTrace(evaluation);
/// assert(fp.dynarray.size(evaluation.comptimeTrace) == 0);
/// ---
void popComptimeTrace(ref Evaluation evaluation) {
	if (!evaluation.traceComptime || fp.dynarray.size(evaluation.comptimeTrace) == 0) return;
	cast(void) fp.dynarray.removeLast(evaluation.comptimeTrace, 1);
}

private bool formatTraceFrame(ref const Evaluation evaluation, ComptimeTraceFrame frame, ref fp.string.String into) {
	const prefix = frame.kind == ComptimeTraceKind.specialization ? "in specialization of `" : "in comptime call to `";
	const named = evaluation.store !is null
		? ecrs.context.findComponent!(doir.core.components.ast.Name)(*evaluation.store, frame.callee)
		: null;
	if (named !is null && evaluation.strings !is null) {
		const spelled = doir.core.strings.text(*evaluation.strings, named.value);
		if (spelled.length > 0) return fp.string.append(into, prefix, spelled, "`");
	}
	return fp.string.append(into, prefix, "#", cast(ulong) frame.callee, "`");
}

private bool reportWithTrace(ref Evaluation evaluation, ecrs.registry.EntityId subject, diagnose.Kind kind, const(char)[] message, const(char)[] hint, const(doir.core.diagnostics.Related)[] related) {
	fp.dynarray.DynamicArray!(fp.string.String) texts;
	fp.dynarray.DynamicArray!(doir.core.diagnostics.Related) combined;
	scope(exit) {
		foreach (ref text; fp.dynarray.slice(texts)) fp.string.free(text);
		fp.dynarray.free(texts);
		fp.dynarray.free(combined);
	}
	foreach (item; related) {
		if (!fp.dynarray.pushBack(combined, item)) {
			evaluation.refused = true;
			return false;
		}
	}
	const frames = fp.dynarray.slice(evaluation.comptimeTrace);
	ecrs.registry.EntityId lastSite = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId lastCallee = ecrs.registry.invalidEntity;
	foreach_reverse (frame; frames) {
		if (frame.site == lastSite && frame.callee == lastCallee) continue;
		lastSite = frame.site;
		lastCallee = frame.callee;
		fp.string.String label;
		if (!formatTraceFrame(evaluation, frame, label)) {
			fp.string.free(label);
			evaluation.refused = true;
			return false;
		}
		if (!fp.dynarray.pushBack(texts, label)) {
			evaluation.refused = true;
			return false;
		}
		const target = frame.site != ecrs.registry.invalidEntity ? frame.site : frame.callee;
		if (!fp.dynarray.pushBack(combined, doir.core.diagnostics.Related([target], fp.string.slice(texts[fp.dynarray.size(texts) - 1])))) {
			evaluation.refused = true;
			return false;
		}
	}
	auto diagnostic = doir.core.diagnostics.create(subject, kind, message, hint, fp.dynarray.slice(combined));
	if (!diagnostic.isNull && fp.dynarray.pushBack(evaluation.diagnostics, diagnostic.get)) return true;
	evaluation.refused = true;
	return false;
}

/// Reports a diagnostic about `subject` (`invalidEntity` for none), with `hint` saying how to fix it and an annotation at each of `related`.
/// Returns false on a refused allocation, which loses the diagnostic and sets `evaluation.refused`.
///
/// Params:
///   evaluation = The evaluation state.
///   subject = The primary subject entity id.
///   kind = The diagnostic or token kind.
///   message = The diagnostic message text.
///   hint = The actionable fix hint text.
///   related = Optional related annotations.
///
/// Returns: True on success, or false on failure or allocation refusal.
/// Examples:
/// ---
/// static import ecrs.registry;
/// static import fp.dynarray;
/// static import ecrs.context;
/// static import diagnose;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = Evaluation(&store);
/// scope(exit) free(evaluation);
/// assert(report(evaluation, ecrs.registry.invalidEntity, diagnose.Kind.error, "broken", "fix it"));
/// assert(fp.dynarray.size(evaluation.diagnostics) == 1);
/// ---
bool report(ref Evaluation evaluation, ecrs.registry.EntityId subject, diagnose.Kind kind, const(char)[] message, const(char)[] hint, const(doir.core.diagnostics.Related)[] related = null) {
	if (evaluation.traceComptime && kind == diagnose.Kind.error && fp.dynarray.size(evaluation.comptimeTrace) > 0)
		return reportWithTrace(evaluation, subject, kind, message, hint, related);
	auto diagnostic = doir.core.diagnostics.create(subject, kind, message, hint, related);
	if (!diagnostic.isNull && fp.dynarray.pushBack(evaluation.diagnostics, diagnostic.get)) return true;
	evaluation.refused = true;
	return false;
}

/// Records that a question about `e` cannot be answered by this implementation yet, because of `reason`, such as a body that needs a comptime host to run (`roadmap.md` Phase 5).
/// Only the first is kept, so the evaluation goes on and a later error is still reported; a caller treats an evaluation with one as neither accepting nor rejecting its program.
/// It cannot fail.
///
/// Params:
///   evaluation = The evaluation state.
///   entity = The target entity id.
///   reason = The `reason` argument.
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = Evaluation(&store);
/// scope(exit) free(evaluation);
/// immutable entity = ecrs.context.addEntity(store);
/// pending(evaluation, entity, "it runs a loop at comptime");
/// pending(evaluation, ecrs.context.addEntity(store), "a later one");
/// assert(evaluation.pendingAt == entity);
/// assert(evaluation.pendingReason == "it runs a loop at comptime");
/// ---
void pending(ref Evaluation evaluation, ecrs.registry.EntityId entity, string reason) {
	assert(entity != ecrs.registry.invalidEntity, "pending with no entity or no reason");
	assert(reason.length, "pending with no entity or no reason");

	if (evaluation.pendingAt != ecrs.registry.invalidEntity) return;
	evaluation.pendingAt = entity;
	evaluation.pendingReason = reason;
}

/// How to fix a `Q-Cycle` chain, the hint of its report.
enum cycleHint = "each answer in this chain needs the next, so none can be found; remove one of those dependencies to break the loop";

/// How to fix a chain longer than `IL-Chain` allows, the hint of its report.
enum chainHint = "shorten the chain of answers, such as by giving an intermediate result a declaration of its own";

// Appends a description of `frame` to `into`, such as "the layout of `node`"; false on refusal.
private bool describe(ref const Evaluation evaluation, Frame frame, ref fp.string.String into) {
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
private bool before(ref const Evaluation evaluation, ecrs.registry.EntityId firstEntity, ecrs.registry.EntityId secondEntity) {
	if (evaluation.positions !is null) {
		auto firstDecl = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*evaluation.store, firstEntity);
		auto secondDecl = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*evaluation.store, secondEntity);
		if (firstDecl !is null && secondDecl !is null && firstDecl.at != secondDecl.at) return doir.core.positions.precedes(*evaluation.positions, firstDecl.at, secondDecl.at);
	}
	return firstEntity < secondEntity;
}

// Builds a cycle's message from `chain`, a rotation starting at its lexically first member, and the annotation at every other member; false on refusal.
private bool describeCycle(ref const Evaluation evaluation, const(Frame)[] chain, ref fp.string.String message, ref fp.dynarray.DynamicArray!(fp.string.String) notes) {
	if (!fp.string.concatenate(message, "Q-Cycle: ")) return false;
	foreach (i, frame; chain) {
		if (!describe(evaluation, frame, message) || !fp.string.concatenate(message, " needs ")) return false;
		if (i == 0) continue;
		fp.string.String note;
		if (!fp.string.concatenate(note, "this is ") || !describe(evaluation, frame, note) || !fp.string.concatenate(note, ", which needs ")
			|| !describe(evaluation, chain[(i + 1) % chain.length], note)) {
			fp.string.free(note);
			return false;
		}
		if (!fp.dynarray.pushBack(notes, note)) return false;
	}
	return describe(evaluation, chain[0], message);
}

// Reports the cycle from `from` up (Q-Cycle), rotated to its lexically first member for deterministic chains.
private bool reportCycle(ref Evaluation evaluation, size_t from) {
	auto frames = fp.dynarray.slice(evaluation.stack)[from .. $];
	assert(frames.length > 0, "a cycle of no frames");
	size_t head = 0;
	foreach (i, frame; frames) {
		if (before(evaluation, frame.entity, frames[head].entity)) head = i;
	}
	fp.dynarray.DynamicArray!Frame chain;
	scope(exit) fp.dynarray.free(chain);
	foreach (i; 0 .. frames.length)
		if (!fp.dynarray.pushBack(chain, frames[(head + i) % frames.length])) {
			evaluation.refused = true;
			return false;
		}
	fp.string.String message;
	fp.dynarray.DynamicArray!(fp.string.String) notes;
	fp.dynarray.DynamicArray!(doir.core.diagnostics.Related) related;
	scope(exit) {
		fp.string.free(message);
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
	fp.string.String text = message.get;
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
/// Params:
///   evaluation = The evaluation state.
///   entity = The target entity id.
///   question = Which evaluation question is being asked.
///
/// Returns: The computed result.
/// Examples:
/// ---
/// static import fp.dynarray;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = Evaluation(&store);
/// scope(exit) free(evaluation);
/// immutable firstEntity = ecrs.context.addEntity(store);
/// assert(begin(evaluation, firstEntity, Question.layout) == Begun.started);
/// assert(begin(evaluation, firstEntity, Question.layout) == Begun.failed);
/// end(evaluation, firstEntity, Question.layout, Answer.failed);
/// assert(fp.dynarray.size(evaluation.diagnostics) == 1);
/// ---
Begun begin(ref Evaluation evaluation, ecrs.registry.EntityId entity, Question question) {
	assert(evaluation.chainLimit > 0, "a chain limit of zero");
	final switch (stateOf(evaluation, entity, question)) {
		case State.answered: return Begun.answered;
		case State.failed: return Begun.failed;
		case State.running:
			foreach (i, frame; fp.dynarray.slice(evaluation.stack))
				if (frame.entity == entity && frame.question == question) {
					cast(void) reportCycle(evaluation, i); // a refusal sets `refused`
					return Begun.failed;
				}
			assert(false, "a running question that is not on the stack");
		case State.unasked: break;
	}
	immutable frame = Frame([entity], question);
	if (fp.dynarray.size(evaluation.stack) >= evaluation.chainLimit) {
		cast(void) reportChain(evaluation, frame); // a refusal sets `refused`
		return Begun.failed;
	}
	if (!fp.dynarray.pushBack(evaluation.stack, frame)) {
		evaluation.refused = true;
		return Begun.failed;
	}
	if (!setState(evaluation, entity, question, State.running)) {
		fp.dynarray.removeLast(evaluation.stack);
		evaluation.refused = true;
		return Begun.failed;
	}
	return Begun.started;
}

/// Outcome passed to `end` when finishing a begun question.
enum Answer : ubyte {
	answered, /// The question succeeded and wrote its answer.
	failed, /// The question failed and reported its diagnostic.
}

/// Finishes answering `question` about `entity`, the latest question `begin` started, as answered or failed.
/// A failure must already have been reported, or have come from a refused allocation or a question it needed failing.
/// It cannot fail: `begin` made room for the state it sets.
///
/// Params:
///   evaluation = The evaluation state.
///   entity = The entity whose question is ending.
///   question = Which question is ending.
///   outcome = Whether the question was answered or failed.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = Evaluation(&store);
/// scope(exit) free(evaluation);
/// immutable firstEntity = ecrs.context.addEntity(store);
/// assert(begin(evaluation, firstEntity, Question.value) == Begun.started);
/// end(evaluation, firstEntity, Question.value, Answer.failed);
/// assert(stateOf(evaluation, firstEntity, Question.value) == State.failed);
/// ---
void end(ref Evaluation evaluation, ecrs.registry.EntityId entity, Question question, Answer outcome) {
	immutable depth = fp.dynarray.size(evaluation.stack);
	assert(depth > 0, "ending a question with an empty stack");
	assert(evaluation.stack[depth - 1].entity == entity, "ending a question for a different entity than the latest begun");
	assert(evaluation.stack[depth - 1].question == question, "ending a different question than the latest begun");
	fp.dynarray.removeLast(evaluation.stack);
	immutable set = setState(evaluation, entity, question, outcome == Answer.answered ? State.answered : State.failed);
	assert(set, "begin made room for every state end sets");
}

private ecrs.registry.EntityId followAliases(ref const ecrs.context.Context store, ecrs.registry.EntityId entity) {
	foreach (hop; 0 .. doir.core.limits.maxChain) {
		const alias_ = ecrs.context.findComponent!(doir.core.components.ast.Alias)(store, entity);
		if (alias_ is null) return entity;
		entity = alias_.target;
	}
	return entity;
}

// Whether `entity` is a `block`-typed value (`x : block = { ... }`), whose body may be skipped by comptime `std.if` (`C-Splice`).
private bool isBlockValue(ref const Evaluation evaluation, ecrs.registry.EntityId entity) {
	auto store = evaluation.store;
	if (!ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, entity)) return false;
	const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*store, entity);
	if (flags !is null && (flags.flags & doir.core.components.ast.Flags.Namespace) != 0) return false;
	const typed = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, entity);
	if (typed is null) return false;
	immutable typeEntity = followAliases(*store, typed.type);
	if (ecrs.context.hasComponent!(doir.core.components.ast.FunctionInputs)(*store, typeEntity)) return false;
	if (evaluation.strings is null) return false;
	const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, typeEntity);
	return named !is null && doir.core.strings.text(*evaluation.strings, named.value) == "block";
}

private bool isStdIfCallee(ref const Evaluation evaluation, ecrs.registry.EntityId callee) {
	if (evaluation.strings is null) return false;
	auto store = evaluation.store;
	immutable target = followAliases(*store, callee);
	const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, target);
	if (named is null || doir.core.strings.text(*evaluation.strings, named.value) != "if") return false;
	const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, target);
	if (parent is null) return false;
	const stdName = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, parent.parent);
	if (stdName is null || doir.core.strings.text(*evaluation.strings, stdName.value) != "std") return false;
	const stdParent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, parent.parent);
	return stdParent !is null && levelOf(evaluation, stdParent.parent) != fp.pointer.notFound;
}

private bool isCompilesCallee(ref const Evaluation evaluation, ecrs.registry.EntityId callee) {
	if (evaluation.strings is null) return false;
	auto store = evaluation.store;
	immutable target = followAliases(*store, callee);
	const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, target);
	if (named is null || doir.core.strings.text(*evaluation.strings, named.value) != "compiles") return false;
	const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, target);
	if (parent is null) return false;
	const nsName = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, parent.parent);
	if (nsName is null) return false;
	const nsText = doir.core.strings.text(*evaluation.strings, nsName.value);
	if (nsText != "std" && nsText != "compiler") return false;
	const nsParent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, parent.parent);
	return nsParent !is null && levelOf(evaluation, nsParent.parent) != fp.pointer.notFound;
}

// If `entity` is a `std.compiles(probe)` or `compiler.compiles(probe)` call, returns `probe` so it is never walked outside the probe sandbox (`C-Compiles`).
private ecrs.registry.EntityId compilesProbeBlock(ref const Evaluation evaluation, ecrs.registry.EntityId entity) {
	auto store = evaluation.store;
	const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, entity);
	if (call is null || !isCompilesCallee(evaluation, call.callee)) return ecrs.registry.invalidEntity;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, entity);
	if (inputs is null || fp.dynarray.size(inputs.related) != 1) return ecrs.registry.invalidEntity;
	return followAliases(*store, inputs.related[0]);
}

private struct SpliceChoice {
	bool comptime = false;
	ecrs.registry.EntityId taken = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId untaken = ecrs.registry.invalidEntity;
}

// If `entity` is a `std.if(cond, then_blk, else_blk)` with a known comptime integer condition, returns `(taken, untaken)` (`C-Splice`).
private SpliceChoice comptimeIfChoice(ref const Evaluation evaluation, ecrs.registry.EntityId entity) {
	auto store = evaluation.store;
	const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, entity);
	if (call is null || !isStdIfCallee(evaluation, call.callee)) return SpliceChoice.init;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, entity);
	if (inputs is null || fp.dynarray.size(inputs.related) != 3) return SpliceChoice.init;
	immutable condEntity = followAliases(*store, inputs.related[0]);
	ulong condBits = 0;
	bool known = false;
	if (const folded = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, condEntity)) {
		if (folded.kind == doir.core.components.semantics.ComptimeKind.integer) {
			condBits = folded.bits;
			known = true;
		}
	} else if (const literal = ecrs.context.findComponent!(doir.core.components.ast.ConstantVal)(*store, condEntity)) {
		if (literal.kind == doir.core.components.ast.ConstantVal.Kind.integer || literal.kind == doir.core.components.ast.ConstantVal.Kind.negativeInteger) {
			condBits = literal.integerValue;
			known = true;
		}
	}
	if (!known) return SpliceChoice.init;
	immutable thenBlock = followAliases(*store, inputs.related[1]);
	immutable elseBlock = followAliases(*store, inputs.related[2]);
	return SpliceChoice(true, condBits != 0 ? thenBlock : elseBlock, condBits != 0 ? elseBlock : thenBlock);
}

private bool containsEntity(const(ecrs.registry.EntityId)[] items, ecrs.registry.EntityId target) {
	foreach (item; items) {
		if (item == target) return true;
	}
	return false;
}

// bounded: `doir.core.limits.maxNesting`, checked on entry
private bool evaluateBlock(ref Evaluation evaluation, ecrs.registry.EntityId block, size_t depth, scope bool delegate(ref Evaluation, ecrs.registry.EntityId) @nogc nothrow answer) {
	if (depth > doir.core.limits.maxNesting) return false;
	auto store = evaluation.store;
	if (!ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, block)) return true;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) deferred;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) walked;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) skipped;
	scope(exit) {
		fp.dynarray.free(deferred);
		fp.dynarray.free(walked);
		fp.dynarray.free(skipped);
	}
	for (size_t i = 0; ; ++i) {
		const blockComponent = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, block);
		if (blockComponent is null || i >= fp.dynarray.size(blockComponent.related)) break;
		immutable entity = blockComponent.related[i];
		cast(void) answer(evaluation, entity); // a failure is reported by `answer`
		if (evaluation.refused) return false;
		if (isBlockValue(evaluation, entity)) {
			if (!fp.dynarray.pushBack(deferred, entity)) { evaluation.refused = true; return false; }
			continue;
		}
		if (ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, entity)) {
			if (!evaluateBlock(evaluation, entity, depth + 1, answer)) return false;
			continue;
		}
		immutable probed = compilesProbeBlock(evaluation, entity);
		if (probed != ecrs.registry.invalidEntity) {
			if (!containsEntity(fp.dynarray.slice(skipped), probed))
				if (!fp.dynarray.pushBack(skipped, probed)) { evaluation.refused = true; return false; }
			continue;
		}
		immutable choice = comptimeIfChoice(evaluation, entity);
		if (!choice.comptime) continue;
		if (choice.untaken != ecrs.registry.invalidEntity && !containsEntity(fp.dynarray.slice(skipped), choice.untaken))
			if (!fp.dynarray.pushBack(skipped, choice.untaken)) { evaluation.refused = true; return false; }
		if (choice.taken != ecrs.registry.invalidEntity && !containsEntity(fp.dynarray.slice(walked), choice.taken)) {
			if (!fp.dynarray.pushBack(walked, choice.taken)) { evaluation.refused = true; return false; }
			if (!evaluateBlock(evaluation, choice.taken, depth + 1, answer)) return false;
		}
	}
	foreach (pendingBlock; fp.dynarray.slice(deferred)) {
		if (containsEntity(fp.dynarray.slice(walked), pendingBlock) || containsEntity(fp.dynarray.slice(skipped), pendingBlock))
			continue;
		if (!evaluateBlock(evaluation, pendingBlock, depth + 1, answer)) return false;
	}
	if (evaluation.checkTerminators && evaluation.demand.checkBlock !is null)
		if (!evaluation.demand.checkBlock(evaluation.demand.context, evaluation, block)) return false;
	return !evaluation.refused;
}

/// Calls `answer(evaluation, e)` with every declaration below `root`, in lexical order: preorder, each block's entries in source order (`C-Order`), skipping untaken branches of comptime `std.if` (`C-Splice`).
/// `answer` begins and ends `Question.value` itself, so a declaration a forward reference already evaluated is answered at once (`R-Order`).
/// Returns false if blocks nest deeper than `IL-Nest` allows, which no parse builds, or if `evaluation.refused` is set when it ends; a declaration that fails is reported by `answer`, not here.
///
/// Params:
///   answer = Callback evaluating one declaration.
///   evaluation = The evaluation state.
///   root = The file or block root entity id.
///
/// Returns: True on success, or false on failure or allocation refusal.
/// Examples:
/// ---
/// static import ecrs.registry;
/// static import ecrs.context;
/// static import doir.core.builders;
/// static import doir.core.strings;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto root = doir.core.builders.createRoot(store);
/// immutable firstDecl = doir.core.builders.pushDeclaration(root, doir.core.strings.StringId(1));
/// auto evaluation = Evaluation(&store);
/// scope(exit) free(evaluation);
/// size_t seen = 0;
/// assert(evaluateFile!((ref Evaluation, ecrs.registry.EntityId entity) { seen += entity == firstDecl; return true; })(evaluation, root.block));
/// assert(seen == 1);
/// ---
bool evaluateFile(alias answer)(ref Evaluation evaluation, ecrs.registry.EntityId root) {
	assert(validateInvariants(evaluation), "evaluation invariants must hold before evaluateFile");

	immutable ok = evaluateBlock(evaluation, root, 0, (ref Evaluation state, ecrs.registry.EntityId entity) => answer(state, entity));

	assert(validateInvariants(evaluation), "evaluation invariants must hold after evaluateFile");
	assert(fp.dynarray.size(evaluation.stack) == 0, "an answer left a question running");
	return ok && !evaluation.refused;
}


// --- tests -------------------------------------------------------------------

version(unittest) {
	// A synthetic program: declaration `i` needs the declarations in `needs[i]`, and its answer is one more than the sum of theirs.
	private struct Program {
		ecrs.registry.EntityId[] declarations;
		ubyte[][] needs;
		ulong[] values;
	}

	// Answers `e` as `Program` says, reading what it needs through `log`.
	// bounded: `IL-Chain`, through `begin`
	private bool answerOf(ref Evaluation evaluation, ref Program program, ecrs.registry.EntityId entity, ReadLog* log) {
		immutable i = cast(size_t) (entity - program.declarations[0]);
		final switch (begin(evaluation, entity, Question.value)) {
			case Begun.answered: return true;
			case Begun.failed: return false;
			case Begun.started: break;
		}
		ulong value = 1;
		bool answered = true;
		foreach (declCount; program.needs[i]) {
			immutable needed = program.declarations[declCount];
			answered = read(evaluation, log, needed) && answerOf(evaluation, program, needed, null) && answered;
			value += program.values[declCount];
		}
		if (answered) program.values[i] = value;
		end(evaluation, entity, Question.value, answered ? Answer.answered : Answer.failed);
		assert(validateInvariants(evaluation), "validateInvariants(evaluation)");

		return answered;
	}

	// DFS cycle model: `marks` is 1 on path, 2 acyclic, 3 cyclic.
	// bounded: the program's declarations, each entered once
	private bool reachesCycle(const ubyte[][] needs, size_t i, ubyte[] marks) {
		if (marks[i] == 1) return true;
		if (marks[i] == 2) return false;
		if (marks[i] == 3) return true;
		marks[i] = 1;
		bool cyclic = false;
		foreach (declCount; needs[i]) cyclic = reachesCycle(needs, declCount, marks) || cyclic;
		marks[i] = cyclic ? 3 : 2;
		return cyclic;
	}
}

@system unittest { // seeded: in lexical order, in a random demand order and with read logs, the answers, failures and cycle reports agree with a model
	static import doir.core.builders;
	enum count = 12;
	auto random = fp.algorithms.createRandom(0xE7A1);
	foreach (round; 0 .. 200) {
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		auto root = doir.core.builders.createRoot(store);
		ecrs.registry.EntityId[count] declarations;
		foreach (ref diagnostic; declarations) diagnostic = doir.core.builders.pushDeclaration(root, doir.core.strings.unnamed);
		assert(declarations[count - 1] == declarations[0] + count - 1, "the test indexes declarations by id");
		ubyte[][count] needs;
		ubyte[3][count] storage;
		foreach (i; 0 .. count) {
			immutable declCount = fp.algorithms.randomBelow(random, 3);
			foreach (k; 0 .. declCount) storage[i][k] = cast(ubyte) fp.algorithms.randomBelow(random, count);
			needs[i] = storage[i][0 .. declCount];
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
			if (order == 0) assert(evaluateFile!((ref Evaluation ev, ecrs.registry.EntityId entity) => answerOf(ev, program, entity, null))(evaluation, root.block), "evaluateFile succeeds");
			else {
				size_t[count] demand;
				foreach (i; 0 .. count) demand[i] = i;
				foreach (i; 0 .. count) {
					immutable j = i + fp.algorithms.randomBelow(random, count - i);
					immutable targetEntity = demand[i];
					demand[i] = demand[j];
					demand[j] = targetEntity;
				}
				foreach (i; demand) {
					fp.dynarray.clear(log.entities);
					immutable asked = stateOf(evaluation, declarations[i], Question.value) != State.unasked;
					cast(void) answerOf(evaluation, program, declarations[i], order == 2 ? &log : null);
					if (order != 2) continue;
					// The log holds exactly what a first answer read, and nothing for one already answered.
					auto logged = fp.dynarray.slice(log.entities);
					assert(logged.length == (asked ? 0 : needs[i].length), "logged.length == (asked ? 0 : needs[i].length)");

					foreach (k, entity; logged) assert(entity == declarations[needs[i][k]], "logged read matches dependency");
				}
			}
			foreach (i; 0 .. count) assert((stateOf(evaluation, declarations[i], Question.value) == State.failed) == cyclic[i], "failure state matches cycle model");
			foreach (ref diagnostic; fp.dynarray.slice(evaluation.diagnostics)) {
				assert(fp.string.startsWith(fp.string.slice(diagnostic.message), "Q-Cycle: "), "fp.string.startsWith(fp.string.slice(d.message), \"Q-Cycle: \")");
				assert(fp.string.slice(diagnostic.hint) == cycleHint, "fp.string.slice(d.hint) == cycleHint");

				assert(cyclic[diagnostic.subject - declarations[0]], "cyclic[d.subject - declarations[0]]");

				foreach (ref firstEntity; fp.dynarray.slice(diagnostic.annotations)) {
					assert(cyclic[firstEntity.target - declarations[0]], "cycle annotation targets cyclic declaration");
					assert(fp.string.slice(firstEntity.message).length, "cycle annotation has message");
				}
			}
			reports[order] = fp.dynarray.size(evaluation.diagnostics);
			assert(!evaluation.refused, "!evaluation.refused");
			assert(validateInvariants(evaluation), "validateInvariants(evaluation)");

		}
		assert(values[0] == values[1], "every demand order gives every answer the same value");
		assert(values[0] == values[2], "every demand order gives every answer the same value");

		bool anyCycle = false;
		foreach (thirdEntity; cyclic) anyCycle |= thirdEntity;
		foreach (reportCount; reports) assert((reportCount > 0) == anyCycle, "cycle report presence matches model");
	}
}

@system unittest { // a cycle is reported once, from its lexically first member, with each other member annotated; a long chain is IL-Chain
	static import doir.core.builders;
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto root = doir.core.builders.createRoot(store);
	immutable firstEntity = doir.core.builders.pushDeclaration(root, doir.core.strings.intern(strings, "a"));
	immutable secondEntity = doir.core.builders.pushDeclaration(root, doir.core.strings.intern(strings, "b"));
	immutable ecrs.registry.EntityId[2] starts = [secondEntity, firstEntity];
	foreach (start; starts) {
		auto evaluation = Evaluation(&store, &strings);
		scope(exit) free(evaluation);
		immutable other = start == firstEntity ? secondEntity : firstEntity;
		assert(begin(evaluation, start, Question.resolution) == Begun.started, "begin(evaluation, start, Question.resolution) == Begun.started");

		assert(begin(evaluation, other, Question.resolution) == Begun.started, "begin(evaluation, other, Question.resolution) == Begun.started");

		assert(begin(evaluation, start, Question.resolution) == Begun.failed, "begin(evaluation, start, Question.resolution) == Begun.failed");

		end(evaluation, other, Question.resolution, Answer.failed);
		end(evaluation, start, Question.resolution, Answer.failed);
		assert(begin(evaluation, other, Question.resolution) == Begun.failed, "a failed question is not asked again");
		assert(fp.dynarray.size(evaluation.diagnostics) == 1, "fp.dynarray.size(evaluation.diagnostics) == 1");

		auto diagnostic = evaluation.diagnostics[0];
		assert(diagnostic.subject == firstEntity, "the chain starts at its lexically first member, whichever was asked first");
		assert(fp.string.slice(diagnostic.message) == "Q-Cycle: the resolution of `a` needs the resolution of `b` needs the resolution of `a`", "fp.string.slice(d.message) == \"Q-Cycle: the resolution of `a...");

		assert(fp.dynarray.size(diagnostic.annotations) == 1, "fp.dynarray.size(d.annotations) == 1");
		assert(diagnostic.annotations[0].target == secondEntity, "d.annotations[0].target == b");

		assert(fp.string.slice(diagnostic.annotations[0].message) == "this is the resolution of `b`, which needs the resolution of `a`", "fp.string.slice(d.annotations[0].message) == \"this is the re...");

	}

	// Past the chain limit, the question that crosses it is reported, annotated with where the chain started.
	auto evaluation = Evaluation(&store, &strings);
	scope(exit) free(evaluation);
	evaluation.chainLimit = 1;
	assert(begin(evaluation, firstEntity, Question.layout) == Begun.started, "begin(evaluation, a, Question.layout) == Begun.started");

	assert(begin(evaluation, secondEntity, Question.layout) == Begun.failed, "begin(evaluation, b, Question.layout) == Begun.failed");

	end(evaluation, firstEntity, Question.layout, Answer.failed);
	auto diagnostic = evaluation.diagnostics[0];
	assert(diagnostic.subject == secondEntity, "d.subject == b");
	assert(fp.string.startsWith(fp.string.slice(diagnostic.message), "IL-Chain: "), "fp.string.startsWith(fp.string.slice(d.message), \"IL-Chain: \")");
	assert(fp.string.slice(diagnostic.hint) == chainHint, "fp.string.slice(d.hint) == chainHint");

	assert(diagnostic.annotations[0].target == firstEntity, "d.annotations[0].target == a");
	assert(fp.string.slice(diagnostic.annotations[0].message) == "the chain starts here", "fp.string.slice(d.annotations[0].message) == \"the chain star...");

}

@system unittest { // a refused allocation fails the question, sets refused, and leaves the stack and states consistent
	static import doir.core.builders;
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto root = doir.core.builders.createRoot(store);
	immutable firstEntity = doir.core.builders.pushDeclaration(root, doir.core.strings.unnamed);
	for (size_t budget = 0;; ++budget) {
		auto evaluation = Evaluation(&store);
		scope(exit) free(evaluation);
		auto allocator = fp.testing.limitAllocations(budget);
		immutable begun = begin(evaluation, firstEntity, Question.value);
		immutable cycled = begun == Begun.started ? begin(evaluation, firstEntity, Question.value) : Begun.failed;
		if (begun == Begun.started) end(evaluation, firstEntity, Question.value, Answer.failed);
		fp.testing.restoreAllocator(allocator);
		assert(validateInvariants(evaluation), "validateInvariants(evaluation)");

		assert(begun == Begun.started || evaluation.refused, "begun == Begun.started || evaluation.refused");

		if (begun == Begun.started && cycled == Begun.failed && fp.dynarray.size(evaluation.diagnostics) == 1) {
			assert(!evaluation.refused, "!evaluation.refused");

			break;
		}
	}
}
