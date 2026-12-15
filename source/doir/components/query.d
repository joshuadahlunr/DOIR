/// The components a query entity carries (`roadmap.md` Phase 1): generic query-engine components live in `ecrs.query.components`, and DOIR adds `QueryDiagnostics` for `doir.core.diagnostics` replay.
/// Every component holding an entity id mixes in `ecrs.relation.Relates` or forwards to one that does (`E-Remap`).
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable from = ecrs.context.addEntity(store), made = ecrs.context.addEntity(store);
/// ecrs.context.addComponent!Provenance(store, made).origin = from;
/// assert(ecrs.context.getComponent!Provenance(store, made).origin == from);
/// ---
module doir.components.query;

static import doir.core.diagnostics;
public import ecrs.query.components;
static import ecrs.registry;
static import fp.dynarray;


@nogc nothrow:


// --- diagnostics -------------------------------------------------------------

/// The diagnostics a query reported during its last run, reported again whenever its memo is reused in a later revision.
struct QueryDiagnostics {
	fp.dynarray.DynamicArray!(doir.core.diagnostics.Diagnostic) items; /// Owned diagnostics released on `finalize`.

	/// The `E-Remap` hook libECRS finds by name.
	///
	/// Params:
	///   self = Input `self`.
	///   remap = Input `remap`.
	///
	/// Examples:
	/// ---
	/// static import ecrs.registry;
	/// static import fp.dynarray;
	/// static import doir.core.diagnostics;
	/// QueryDiagnostics list;
	/// scope(exit) list.finalize();
	/// assert(fp.dynarray.pushBack(list.items, doir.core.diagnostics.Diagnostic([1])));
	/// immutable ecrs.registry.EntityId[2] remap = [0, 3];
	/// QueryDiagnostics.remapEntities(list, remap[]);
	/// assert(list.items[0].subject == 3);
	/// ---
	static void remapEntities(ref QueryDiagnostics self, const(ecrs.registry.EntityId)[] remap) @nogc nothrow {
		foreach (ref diagnostic; fp.dynarray.slice(self.items))
			doir.core.diagnostics.Diagnostic.remapEntities(diagnostic, remap);
	}

	/// Releases the diagnostics and the list.
	///
	/// Examples:
	/// ---
	/// static import fp.dynarray;
	/// static import doir.core.diagnostics;
	/// QueryDiagnostics list;
	/// assert(fp.dynarray.pushBack(list.items, doir.core.diagnostics.Diagnostic([1])));
	/// list.finalize();
	/// assert(list.items.isNull);
	/// ---
	void finalize() @nogc nothrow {
		foreach (ref diagnostic; fp.dynarray.slice(items)) doir.core.diagnostics.free(diagnostic);
		fp.dynarray.free(items);
	}
}

@system unittest { // libECRS silently skips a holder whose hook is not `@nogc nothrow`; every holder of an entity id must pass (E-Remap)
	static assert(ecrs.registry.hasRemapEntities!Reads, "Reads supports entity remapping");
	static assert(ecrs.registry.hasRemapEntities!ReportingReads, "ReportingReads supports entity remapping");
	static assert(ecrs.registry.hasRemapEntities!Outputs, "Outputs supports entity remapping");
	static assert(ecrs.registry.hasRemapEntities!CreatedEntities, "CreatedEntities supports entity remapping");
	static assert(ecrs.registry.hasRemapEntities!Provenance, "Provenance supports entity remapping");
	static assert(ecrs.registry.hasRemapEntities!QueryDiagnostics, "QueryDiagnostics supports entity remapping");
	static assert(ecrs.registry.hasRemapEntities!(doir.core.diagnostics.Annotation), "Annotation supports entity remapping");
	static assert(ecrs.registry.hasRemapEntities!ProvisionalOn, "ProvisionalOn supports entity remapping");
}
