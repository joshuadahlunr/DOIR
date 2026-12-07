/// The components that describe a type or a symbol beyond its layout: a function's or static's ABI symbol and the pointer or array a type is (`doir.spec.md` Part II §1).
/// Every one holding an entity id mixes in `ecrs.relation.Relates` (`E-Remap`).
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable u8 = ecrs.context.addEntity(store), p = ecrs.context.addEntity(store);
/// *ecrs.context.addComponent!Pointer(store, p) = Pointer([u8], 4);
/// assert(ecrs.context.getComponent!Pointer(store, p).pointee == u8);
/// ---
module doir.core.components.types;

static import doir.core.strings;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;

@nogc nothrow:


// --- types and layout --------------------------------------------------------

/// The ABI symbol of a function or static: the `R-Mangle` name unless `M-SymbolName` set one.
struct SymbolName {
	doir.core.strings.StringId value; /// The interned symbol.
}

/// A pointer or array type: ⟨pointee, length⟩, a length of 0 being a pointer and any other an array of that many elements.
struct Pointer {
	mixin ecrs.relation.Relates!"pointee";
	ulong length = 0; /// 0 for a pointer, the element count for an array.
}

@system unittest { // libECRS silently skips a holder whose hook is not `@nogc nothrow`; every holder of an entity id must pass (E-Remap)
	static assert(ecrs.registry.hasRemapEntities!Pointer, "Pointer must have remapEntities");
}

version(unittest) static import doir.core.testing;

@system unittest { // Pointer holds an entity id, which a compaction rewrites (E-Remap)
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);

	immutable spare = doir.core.testing.addEntity(store);
	immutable pointee = doir.core.testing.addEntity(store);
	immutable ptr = doir.core.testing.addEntity(store);
	doir.core.testing.addComponent!Pointer(store, ptr) = Pointer([pointee], 0);
	assert(ecrs.context.removeEntity(store, spare), "ecrs.context.removeEntity(store, spare)");

	assert(ecrs.context.compact(store), "ecrs.context.compact(store)");

	immutable moved = cast(ecrs.registry.EntityId) (ptr - 1);
	assert(ecrs.context.getComponent!Pointer(store, moved).pointee == pointee - 1, "ecrs.context.getComponent!Pointer(store, moved).pointee == po...");

	assert(ecrs.context.getComponent!Pointer(store, moved).length == 0, "ecrs.context.getComponent!Pointer(store, moved).length == 0");

}
