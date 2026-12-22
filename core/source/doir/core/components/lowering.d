/// Shared lowering and JIT components written on entities in the libECRS store (`REG-Virt`, `REG-Phys`, `L-Embed`, `roadmap.md` Phase 8).
/// Per-target register components (`VirtualReg`, `PhysicalReg`) are indexed by target id so DOIRcore's intrinsic JIT and DOIR's multi-target descent share the exact same storage layout.
/// Every component holding an entity id mixes in `ecrs.relation.Relates` so renumbering (`E-Remap`) updates it automatically.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable entity = ecrs.context.addEntity(store);
/// assert(setPerTarget!VirtualReg(store, entity, 0, VirtualReg(7)));
/// assert(findPerTarget!VirtualReg(store, entity, 0).id == 7);
/// ---
module doir.core.components.lowering;

static import doir.core.components.ast;
static import doir.core.components.semantics;
static import doir.core.components.types;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;
static import fp.pointer;

version(unittest) static import fp.testing;

@nogc nothrow:


// --- register components -----------------------------------------------------

/// A binding's internal virtual register for one target (`REG-Virt`).
struct VirtualReg {
	uint id; /// The `VRegId`.
}

/// A binding's assigned hardware register or spill slot for one target (`REG-Phys`).
struct PhysicalReg {
	/// Which of the two the binding was given.
	enum Kind : ubyte { register, spill }

	uint value; /// The `PRegId`, or the spill slot's byte offset.
	Kind kind = Kind.register; /// A register or a spill slot.
}

/// Emitted section index and byte range for one lowered entity after section placement (`AT-Core` ID 17, target-keyed).
struct CodeSpan {
	size_t section = 0; /// Output section index (`compiler.section`).
	ulong startOffset = 0; /// Start byte offset within the section.
	ulong endOffset = 0; /// Exclusive end byte offset within the section.
}

/// Maximum number of callee-saved hardware registers tracked per function in `FrameLayout` (`REG-Phys`).
enum size_t maxCalleeSavedRegisters = 32;

/// Per-function frame size, alignment, and callee-saved registers for one target (`REG-Phys`, `AT-Core` ID 22, target-keyed).
struct FrameLayout {
	ulong frameSize = 0; /// Total stack frame size in bytes (excluding return address).
	ulong frameAlignment = 16; /// Required stack frame alignment in bytes (power of two).
	ulong calleeSavedMask = 0; /// Bitmask of callee-saved general registers `0..63` saved by the prologue.
	uint calleeSavedCount = 0; /// Number of ordered callee-saved register ids recorded in `calleeSaved`.
	uint[maxCalleeSavedRegisters] calleeSaved = 0; /// Ordered callee-saved register ids saved by the prologue.
	bool hasDynamicStack = false; /// True when the function uses `std.stack.push`/`restore` and must anchor its frame pointer (`MEM-Stack`).
}

/// Per-allocation signed byte offset from the function frame base for `std.stack.allocate` (`REG-Phys`, `AT-Core` ID 23, target-keyed).
struct StackOffset {
	long offset = 0; /// Signed byte offset from the frame base (`rbp` / `sp`).
}

/// Target-keyed GC safepoint statepoint metadata (`AT-Core` ID 34, `E-Remap`).
struct GcSafepoint {
	mixin ecrs.relation.Relates!"statepoint";
	ulong safepointId = 0; /// Unique safepoint identifier within the function or module.
	ulong codeOffset = 0; /// Emitted byte offset of the safepoint return address inside its function.
}

/// Target-keyed exception landing pad and action metadata for LSDA emission (`AT-Core` ID 35, `E-Remap`).
struct UnwindLsda {
	mixin ecrs.relation.Relates!("landingPad", "actionType");
	ulong typeIndex = 0; /// Positive catch-type filter index, or `0` for cleanup-only landing pads.
	ubyte isCleanup = 0; /// Non-zero when the landing pad runs cleanup actions on unwind.
}

/// Out-of-band CFG successor labels attached to a statement or call (`CFG-Edge`, `AT-Core` ID 15, `E-Remap`).
struct ExtraSuccessor {
	mixin ecrs.relation.Relates;
}

/// Whether `C` is one of the target-keyed core ECRS components (`T-Split`).
enum bool isPerTarget(C) = is(C == VirtualReg) || is(C == PhysicalReg) || is(C == CodeSpan)
	|| is(C == FrameLayout) || is(C == StackOffset) || is(C == GcSafepoint) || is(C == UnwindLsda)
	|| is(C == doir.core.components.ast.Alias) || is(C == doir.core.components.ast.TypeOf)
	|| is(C == doir.core.components.semantics.Comptime) || is(C == doir.core.components.types.FieldLayout);


// --- structured/flattened correspondence and JIT metadata --------------------

/// Structural role of a flattened DOIR entity within its source control-flow region (`roadmap.md` Phase 8).
enum RegionRole : ubyte {
	statement, /// Ordinary flattened statement, binding, or parameter.
	ifThen, /// Label marking the entry of a runtime `std.if` then-branch.
	ifElse, /// Label marking the entry of a runtime `std.if` else-branch.
	ifJoin, /// Label marking the join after a runtime `std.if`.
	loopHeader, /// Label marking the condition header of `std.while` or `std.for`.
	loopBody, /// Label marking the body entry of a loop.
	loopStep, /// Label marking the step block of `std.for`.
	loopExit, /// Label marking the exit after a loop.
	loopBackEdge, /// Unconditional jump returning to `loopHeader`.
}

/// Provenance link from a flattened DOIR entity back to the structured source declaration that produced it (`E-Remap`).
/// Omitted when `compiler.disable_lowering_provenance()` is active.
struct LoweredFrom {
	mixin ecrs.relation.Relates!"source";
	RegionRole role = RegionRole.statement; /// Structural role of this entity within its source region.
}

/// Classification of side effects on a lowered IR statement (`T-Order`, `C-Order`, `MEM-Volatile`, `MEM-Atomic`, `ir-design.md` §2).
enum EffectKind : ubyte {
	pure_, /// Pure value computation with no observable side effect.
	memoryRead, /// Pointer or stack memory read.
	memoryWrite, /// Pointer or stack memory mutation.
	volatileIo, /// Volatile MMIO or signal-boundary load/store (`MEM-Volatile`).
	atomic, /// Lock-free atomic memory operation or fence (`MEM-Atomic`).
	osEffect, /// Operating-system call, assertion, or program halt.
	call, /// Direct intra-target or external function call.
	bridgeBarrier, /// Cross-target `T-Bridge` call acting as an ordering barrier across targets (`T-Order`).
}

/// Internal state-token data edge threading effect order through lowered statements (`T-Order`, `E-Remap`).
/// `previous` links to the immediately preceding effectful statement (or `invalidEntity` for the first effect in a function).
struct EffectEdge {
	mixin ecrs.relation.Relates!"previous";
	EffectKind kind = EffectKind.pure_; /// Effect category of this statement.
}

/// Compiled JIT artifact attached directly to a compiled function entity in the entity store (`L-Embed`).
/// Owned by the live `doir.core.jit.Jit` instance and removed on `free`.
struct JitCompiled {
	mixin ecrs.relation.Relates!"lowered";
	void* entry = null; /// Callable native `extern(C)` entry point (or lazy stub), or null for non-native plugins.
	const(char)[] backendName = null; /// Name of the `JitBackendPlugin` that compiled this function (e.g. `"x64"`, `"mizu"`).
	size_t slot = 0; /// Function slot index in the backend plugin runtime (GOT slot for native, entry index for VM).
	uint codeSize = 0; /// Emitted native byte count, opcode count, or zero if interpreted.
	bool lazyStub = false; /// True while `entry` still points to the lazy compilation stub before its first call.
}


// --- per-target component helpers --------------------------------------------

/// The libECRS component id of per-target component `C` for target index `target` (`T-Split`).
/// Target `0` uses the ordinary static `ecrs.registry.componentId!C()` as a zero-overhead fast path; extra targets `>= 1` register lazily as `<name>@target<τ>`.
/// Returns `fp.pointer.notFound` if registration is refused.
///
/// Params:
///   C = Target-keyed component type (`Alias`, `TypeOf`, `Comptime`, `FieldLayout`, `VirtualReg`, `PhysicalReg`, or `CodeSpan`).
///   target = Zero-based target index (0 for a single-target build or DOIRcore's intrinsic target).
///
/// Returns: Registered component id, or `fp.pointer.notFound` on refusal.
///
/// Examples:
/// ---
/// assert(perTargetComponent!VirtualReg(0) == perTargetComponent!VirtualReg(0));
/// assert(perTargetComponent!VirtualReg(0) != perTargetComponent!VirtualReg(1));
/// assert(perTargetComponent!PhysicalReg(0) != perTargetComponent!VirtualReg(0));
/// ---
size_t perTargetComponent(C)(size_t target) @trusted if (isPerTarget!C) {
	if (target == 0) return ecrs.registry.componentId!C();
	// The name is built on the stack so looking up an already-registered id never allocates.
	enum prefix = ecrs.registry.componentName!C ~ "@target";
	char[20] digits = void;
	size_t first = digits.length;
	do digits[--first] = cast(char) ('0' + target % 10);
	while ((target /= 10) != 0);
	char[prefix.length + digits.length + 1] name = void;
	immutable length = prefix.length + digits.length - first;
	foreach (i, character; prefix) name[i] = character;
	foreach (i, character; digits[first .. $]) name[prefix.length + i] = character;
	name[length] = '\0';
	immutable existing = ecrs.registry.idOf(name.ptr);
	if (existing != fp.pointer.notFound) return existing;
	return ecrs.registry.registerType(name[0 .. length], ecrs.registry.freshId(), C.sizeof, ecrs.registry.hooksFor!C());
}

/// Read-only pointer to `entity`'s per-target component `C` for `target`, or null if absent.
///
/// Params:
///   C = Target-keyed component type.
///   store = Entity store.
///   entity = Target entity id.
///   target = Zero-based target index.
///
/// Returns: Const pointer to the component, or null if absent.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// assert(findPerTarget!PhysicalReg(store, ecrs.context.addEntity(store), 0) is null);
/// ---
const(C)* findPerTarget(C)(ref const ecrs.context.Context store, ecrs.registry.EntityId entity, size_t target) @trusted if (isPerTarget!C) {
	if (target == 0) return ecrs.context.findComponent!C(store, entity);
	immutable id = perTargetComponent!C(target);
	return id == fp.pointer.notFound ? null : cast(const(C)*) ecrs.context.findComponent(store, entity, id, C.sizeof);
}

/// Writes `value` as `entity`'s per-target component `C` for `target` directly in `store` (adding or overwriting it).
/// Returns `false` if component registration or storage allocation is refused.
///
/// Params:
///   C = Target-keyed component type.
///   store = Entity store.
///   entity = Target entity id.
///   target = Zero-based target index.
///   value = Component value to store.
///
/// Returns: `true` on success, `false` on allocation refusal.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable entity = ecrs.context.addEntity(store);
/// assert(setPerTarget!PhysicalReg(store, entity, 0, PhysicalReg(3, PhysicalReg.Kind.register)));
/// assert(findPerTarget!PhysicalReg(store, entity, 0).value == 3);
/// ---
bool setPerTarget(C)(ref ecrs.context.Context store, ecrs.registry.EntityId entity, size_t target, C value) @trusted if (isPerTarget!C) {
	if (target == 0) return ecrs.context.setComponent!C(store, entity, value);
	immutable id = perTargetComponent!C(target);
	if (id == fp.pointer.notFound) return false;
	auto existing = cast(C*) ecrs.context.findForWriting(store, entity, id, C.sizeof);
	if (existing !is null) {
		*existing = value;
		return true;
	}
	auto added = cast(C*) ecrs.context.addComponent(store, entity, id, C.sizeof);
	if (added is null) return false;
	*added = value;
	return true;
}

/// Removes `entity`'s per-target component `C` for `target` from `store` if present.
///
/// Params:
///   C = Target-keyed component type.
///   store = Entity store.
///   entity = Target entity id.
///   target = Zero-based target index.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable entity = ecrs.context.addEntity(store);
/// assert(setPerTarget!VirtualReg(store, entity, 0, VirtualReg(2)));
/// removePerTarget!VirtualReg(store, entity, 0);
/// assert(findPerTarget!VirtualReg(store, entity, 0) is null);
/// ---
void removePerTarget(C)(ref ecrs.context.Context store, ecrs.registry.EntityId entity, size_t target) @trusted if (isPerTarget!C) {
	if (target == 0) {
		cast(void) ecrs.context.removeComponent!C(store, entity);
		return;
	}
	immutable id = perTargetComponent!C(target);
	if (id == fp.pointer.notFound) return;
	cast(void) ecrs.context.removeComponent(store, entity, id);
}


// --- tests -------------------------------------------------------------------

@system unittest { // per-target register components isolate targets and handle overwrite/removal
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	immutable entity = ecrs.context.addEntity(store);
	assert(setPerTarget!VirtualReg(store, entity, 0, VirtualReg(4)), "sets target 0 virtual reg");
	assert(setPerTarget!VirtualReg(store, entity, 1, VirtualReg(9)), "sets target 1 virtual reg");
	assert(findPerTarget!VirtualReg(store, entity, 0).id == 4, "reads target 0 virtual reg");
	assert(findPerTarget!VirtualReg(store, entity, 1).id == 9, "reads target 1 virtual reg");
	assert(setPerTarget!VirtualReg(store, entity, 0, VirtualReg(12)), "overwrites target 0 virtual reg");
	static assert(ecrs.registry.hasRemapEntities!GcSafepoint, "GcSafepoint must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!UnwindLsda, "UnwindLsda must have remapEntities");
	assert(setPerTarget!FrameLayout(store, entity, 1, FrameLayout(64, 16, 0x3, 2)), "sets target 1 frame layout");
	assert(findPerTarget!FrameLayout(store, entity, 1).frameSize == 64, "reads target 1 frame size");
	assert(setPerTarget!StackOffset(store, entity, 1, StackOffset(-24)), "sets target 1 stack offset");
	assert(findPerTarget!StackOffset(store, entity, 1).offset == -24, "reads target 1 stack offset");
	assert(findPerTarget!VirtualReg(store, entity, 0).id == 12, "updated target 0 virtual reg");
	removePerTarget!VirtualReg(store, entity, 0);
	assert(findPerTarget!VirtualReg(store, entity, 0) is null, "removed target 0 virtual reg");
	assert(findPerTarget!VirtualReg(store, entity, 1).id == 9, "target 1 virtual reg untouched");

	assert(setPerTarget!PhysicalReg(store, entity, 0, PhysicalReg(16, PhysicalReg.Kind.spill)), "sets spill slot");
	const physical = findPerTarget!PhysicalReg(store, entity, 0);
	assert(physical !is null, "physical reg exists");
	assert(physical.kind == PhysicalReg.Kind.spill, "spill kind preserved");
	assert(physical.value == 16, "spill offset preserved");

	auto previous = fp.testing.limitAllocations(0);
	immutable refused = !setPerTarget!PhysicalReg(store, entity, 9999, PhysicalReg(1, PhysicalReg.Kind.register));
	fp.testing.restoreAllocator(previous);
	assert(refused, "refused allocation returns false cleanly");

	// Target-0 static fast path shares storage directly with ordinary static components; target 1 stays isolated (T-Split).
	immutable typeA = ecrs.context.addEntity(store), typeB = ecrs.context.addEntity(store);
	assert(setPerTarget!(doir.core.components.ast.TypeOf)(store, entity, 0, doir.core.components.ast.TypeOf([typeA])), "sets target 0 TypeOf");
	assert(setPerTarget!(doir.core.components.ast.TypeOf)(store, entity, 1, doir.core.components.ast.TypeOf([typeB])), "sets target 1 TypeOf");
	assert(ecrs.context.getComponent!(doir.core.components.ast.TypeOf)(store, entity).type == typeA, "target 0 uses static TypeOf fast path");
	assert(findPerTarget!(doir.core.components.ast.TypeOf)(store, entity, 1).type == typeB, "target 1 uses dynamic TypeOf");
	assert(setPerTarget!(doir.core.components.types.FieldLayout)(store, entity, 0, doir.core.components.types.FieldLayout(32)), "sets target 0 FieldLayout");
	assert(setPerTarget!(doir.core.components.types.FieldLayout)(store, entity, 1, doir.core.components.types.FieldLayout(64)), "sets target 1 FieldLayout");
	assert(findPerTarget!(doir.core.components.types.FieldLayout)(store, entity, 0).offsetBits == 32, "target 0 FieldLayout preserved");
	assert(findPerTarget!(doir.core.components.types.FieldLayout)(store, entity, 1).offsetBits == 64, "target 1 FieldLayout preserved");
	assert(setPerTarget!CodeSpan(store, entity, 0, CodeSpan(1, 16, 48)), "sets target 0 CodeSpan");
	assert(findPerTarget!CodeSpan(store, entity, 0).endOffset == 48, "reads target 0 CodeSpan");
}

@system unittest { // E-Remap hooks exist on all entity-holding lowering components
	static assert(ecrs.registry.hasRemapEntities!LoweredFrom, "LoweredFrom must implement remapEntities");
	static assert(ecrs.registry.hasRemapEntities!EffectEdge, "EffectEdge must implement remapEntities");
	static assert(ecrs.registry.hasRemapEntities!ExtraSuccessor, "ExtraSuccessor must implement remapEntities");
	static assert(ecrs.registry.hasSerialize!ExtraSuccessor, "ExtraSuccessor must implement serialize hooks");
	static assert(ecrs.registry.hasRemapEntities!JitCompiled, "JitCompiled must implement remapEntities");
}
