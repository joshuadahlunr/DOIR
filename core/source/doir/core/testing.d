/// Test-only helpers shared by this repository's unittests.
/// Compiled only under `-unittest`.
module doir.core.testing;

static import ecrs.context;
static import ecrs.registry;

version(unittest):

@nogc nothrow:


// --- store setup -------------------------------------------------------------

/// Adds an entity to `store`, as `ecrs.context.addEntity` does, for tests: a refused allocation fails the test with an assert instead of returning `invalidEntity`.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// assert(addEntity(store) != addEntity(store));
/// ---
package(doir) ecrs.registry.EntityId addEntity(ref ecrs.context.Context store) {
	immutable entity = ecrs.context.addEntity(store);
	assert(entity != ecrs.registry.invalidEntity, "allocation refused");
	return entity;
}

/// Adds component `C` to `entity`, as `ecrs.context.addComponent` does, for tests: a refused allocation fails the test with an assert instead of returning null.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable entity = addEntity(store);
/// addComponent!int(store, entity) = 4;
/// assert(ecrs.context.getComponent!int(store, entity) == 4);
/// ---
package(doir) ref C addComponent(C)(ref ecrs.context.Context store, ecrs.registry.EntityId entity) {
	auto component = ecrs.context.addComponent!C(store, entity);
	assert(component !is null, "allocation refused");
	return *component;
}
