/// Schedules and memoized incremental ECS systems over DOIR's `QueryEngine`, backed by `ecrs.query.schedules`.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.schedules;
/// static import doir.query;
/// struct Doubling {
/// 	alias Key = int;
/// 	alias Value = int;
/// 	static int compute(ref doir.query.QueryEngine engine, int key) @nogc nothrow { return 2 * key; }
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// immutable int[3] keys = [1, 2, 3];
/// assert(ecrs.schedules.sequential(engine, demanding!Doubling(keys[]), whenChangedAt(demanding!Doubling(keys[0 .. 1]), null)));
/// ---
module doir.schedules;

static import doir.components.query;
static import doir.query;
static import ecrs.context;
static import ecrs.query.schedules;
public import ecrs.query.schedules : Demanding, demanding, Memo, runSystem, System, WhenChangedAt, whenChangedAt;
static import ecrs.registry;
static import ecrs.relation;
static import ecrs.schedules;
static import fp.dynarray;

version(unittest) static import fp.string;


@nogc nothrow:


/// True if `S` conforms to the incremental system protocol for DOIR's `QueryEngine`: declares component `S.Tag` and `static bool run(ref doir.query.QueryEngine, ecrs.registry.EntityId) @nogc nothrow`.
///
/// Params:
///   S = Candidate system struct.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// struct Seen {
/// 	alias Tag = int;
/// 	static bool run(ref doir.query.QueryEngine engine, ecrs.registry.EntityId entity) @nogc nothrow { return true; }
/// }
/// static assert(isSystem!Seen);
/// static assert(!isSystem!int);
/// ---
enum isSystem(S) = ecrs.query.schedules.isSystem!(S, doir.query.QueryEngine);

version(unittest) {
	static import doir.core.testing;
	static import ecrs.relation;

	private struct Gauge {
		int value;
	}

	// Polarity(e) is the sign of e's Gauge, so changing the amount without changing its sign keeps Polarity's value (early cutoff).
	private struct Polarity {
		alias Key = ecrs.relation.Relation!1;
		alias Value = int;
		static int compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow {
			if (!doir.query.read(engine, key.related[0])) return 0;
			immutable value = ecrs.context.getComponent!Gauge(*engine.store, key.related[0]).value;
			return value < 0 ? -1 : value > 0;
		}
	}

	// The domain of `Levels`: an entity's level, which it reports when it is negative.
	private struct Level {
		int value;
	}

	// The entity whose Polarity a Levels entity adds to its own level.
	private struct Watch {
		mixin ecrs.relation.Relates!"other";
	}

	private shared size_t levelRuns;

	// A system over Level reporting each negative level, visited in descending id order through its Order hook.
	private struct Levels {
		alias Tag = Level;
		alias Order = long;
		static long orderOf(ref doir.query.QueryEngine, ecrs.registry.EntityId entity) @nogc nothrow { return -cast(long) entity; }
		static int compare(ref doir.query.QueryEngine, ref const long first, ref const long second) @nogc nothrow { return first < second ? -1 : first > second; }
		static bool run(ref doir.query.QueryEngine engine, ecrs.registry.EntityId entity) @nogc nothrow {
			static import core.atomic;
			static import diagnose;
			core.atomic.atomicOp!"+="(levelRuns, 1);
			long value = ecrs.context.getComponent!Level(*engine.store, entity).value;
			if (auto walk = ecrs.context.findComponent!Watch(*engine.store, entity)) {
				const sign = doir.query.query!Polarity(engine, Polarity.Key([walk.other]));
				if (sign is null) return false;
				value += *sign;
			}
			if (value >= 0) return true;
			// The level, not the entity: workers may number entities differently, as they make spare query entities in batches of their own.
			auto message = fp.string.joined("negative ", value);
			if (message.isNull) return false;
			scope(exit) fp.string.free(message.get);
			return doir.query.report(engine, entity, diagnose.Kind.error, fp.string.slice(message.get), "make it positive") && false;
		}
	}

	private size_t stepRuns;
	private bool stepSucceeds = true;
	private bool step(ref doir.query.QueryEngine) {
		++stepRuns;
		return stepSucceeds;
	}

}

@system unittest { // demanding: batches as steps of a schedule, on workers or not
	static import bc.threadpool;
	auto pool = bc.threadpool.create(4);
	assert(pool !is null, "pool !is null");
	scope(exit) bc.threadpool.free(pool);
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto engine = doir.query.create(store);
	scope(exit) doir.query.free(engine);
	engine.workers = pool;
	Polarity.Key[32] keys;
	foreach (i, ref k; keys) {
		immutable entity = doir.core.testing.addEntity(store);
		doir.core.testing.addComponent!Gauge(store, entity).value = cast(int) i - 16;
		k = Polarity.Key([entity]);
	}
	assert(ecrs.schedules.sequential(engine, demanding!Polarity(keys[0 .. 16]), ecrs.schedules.parallel(null, demanding!Polarity(keys[16 .. $]))), "ecrs.schedules.sequential(engine, demanding!Polarity(keys...");
	foreach (i, k; keys) assert(*doir.query.query!Polarity(engine, k) == (i < 16 ? -1 : i > 16), "*doir.query.query!Polarity(engine, k) == (i < 16 ? -...");
}

@system unittest { // whenChangedAt: runs on a newer ChangedAt, follows early cutoff through a watched query, and retries after failing
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto engine = doir.query.create(store);
	scope(exit) doir.query.free(engine);
	immutable input = doir.core.testing.addEntity(store), other = doir.core.testing.addEntity(store);
	doir.core.testing.addComponent!Gauge(store, input).value = 1;
	assert(*doir.query.query!Polarity(engine, Polarity.Key([input])) == 1, "*doir.query.query!Polarity(engine, Polarity.Key([input]))...");
	immutable polarity = doir.query.find!Polarity(engine, Polarity.Key([input]));
	immutable ecrs.registry.EntityId[1] watchInput = [input], watchPolarity = [polarity];

	stepRuns = 0;
	doir.query.Revision verified = 0;
	assert(whenChangedAt(engine, &step, verified, watchInput[]), "whenChangedAt(engine, &step, verified, watchInput[])");
	assert(stepRuns == 1, "stepRuns == 1");
	assert(verified == engine.revision, "verified == engine.revision");
	assert(whenChangedAt(engine, &step, verified, watchInput[]), "whenChangedAt(engine, &step, verified, watchInput[])");
	assert(stepRuns == 1, "stepRuns == 1");

	// A change to an entity it does not watch leaves it alone; one to its input runs it.
	doir.query.beginRevision(engine);
	assert(doir.query.markChanged(engine, other), "doir.query.markChanged(engine, other)");
	assert(whenChangedAt(engine, &step, verified, watchInput[]), "whenChangedAt(engine, &step, verified, watchInput[])");
	assert(stepRuns == 1, "stepRuns == 1");
	assert(verified == engine.revision, "verified == engine.revision");
	doir.query.beginRevision(engine);
	assert(doir.query.markChanged(engine, input), "doir.query.markChanged(engine, input)");
	assert(whenChangedAt(engine, &step, verified, watchInput[]), "whenChangedAt(engine, &step, verified, watchInput[])");
	assert(stepRuns == 2, "stepRuns == 2");

	// Watching the query: an amount that keeps its sign re-runs Polarity to the same value, which does not count; one that flips it does.
	verified = 0;
	auto bound = whenChangedAt(&step, watchPolarity[]);
	assert(bound(engine), "bound(engine)");
	assert(stepRuns == 3, "stepRuns == 3");
	doir.query.beginRevision(engine);
	ecrs.context.getForWriting!Gauge(store, input).value = 7;
	assert(doir.query.markChanged(engine, input), "doir.query.markChanged(engine, input)");
	assert(bound(engine), "bound(engine)");
	assert(stepRuns == 3, "stepRuns == 3");
	doir.query.beginRevision(engine);
	ecrs.context.getForWriting!Gauge(store, input).value = -7;
	assert(doir.query.markChanged(engine, input), "doir.query.markChanged(engine, input)");
	assert(bound(engine), "bound(engine)");
	assert(stepRuns == 4, "stepRuns == 4");
	assert(*doir.query.query!Polarity(engine, Polarity.Key([input])) == -1, "*doir.query.query!Polarity(engine, Polarity.Key([input]))...");

	// A failed run keeps its old VerifiedAt, so the next call runs it again.
	doir.query.beginRevision(engine);
	assert(doir.query.markChanged(engine, input), "doir.query.markChanged(engine, input)");
	stepSucceeds = false;
	immutable before = verified;
	assert(!whenChangedAt(engine, &step, verified, watchInput[]), "!whenChangedAt(engine, &step, verified, watchInput[])");
	assert(verified == before, "verified == before");
	assert(stepRuns == 5, "stepRuns == 5");
	stepSucceeds = true;
	assert(whenChangedAt(engine, &step, verified, watchInput[]), "whenChangedAt(engine, &step, verified, watchInput[])");
	assert(stepRuns == 6, "stepRuns == 6");
}


@system unittest { // runSystem: visits the domain whole, then what changes reach, entering, leaving and reporting in its order, on one thread or on workers
	static import bc.threadpool;
	static import core.atomic;
	static import diagnose;
	static import fp.string;
	static assert(ecrs.registry.hasRemapEntities!(doir.components.query.SystemState!Levels), "ecrs.registry.hasRemapEntities!(doir.components.query.Sys...");
	auto pool = bc.threadpool.create(4);
	assert(pool !is null, "pool !is null");
	scope(exit) bc.threadpool.free(pool);
	fp.string.String[2] reports;
	scope(exit) foreach (ref record; reports) fp.string.free(record);
	foreach (run, workers; [null, pool]) {
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		auto engine = doir.query.create(store);
		scope(exit) doir.query.free(engine);
		engine.workers = workers;
		diagnose.Manager manager;
		scope(exit) diagnose.free(manager);
		engine.diagnostics = &manager;
		// Levels: -2, -1, 0, 1, ... so entities 1 and 2 report.
		ecrs.registry.EntityId[8] es;
		foreach (i, ref entity; es) {
			entity = doir.core.testing.addEntity(store);
			doir.core.testing.addComponent!Level(store, entity).value = cast(int) i - 2;
		}
		immutable outsider = doir.core.testing.addEntity(store); // no Level, so never visited
		immutable gauge = doir.core.testing.addEntity(store);
		doir.core.testing.addComponent!Gauge(store, gauge).value = 1;
		doir.core.testing.addComponent!Watch(store, es[2]) = Watch([gauge]); // level 0, plus the gauge's sign
		alias M = Memo!Levels;
		void record() {
			foreach (ref declaration; fp.dynarray.slice(manager.diagnostics)) {
				assert(fp.string.concatenate(reports[run], fp.string.slice(declaration.message)), "fp.string.concatenate(reports[run], fp.string.slice(d.mes...");
				assert(fp.string.concatenate(reports[run], "\n"), "fp.string.concatenate(reports[run], \"\\n\")");
				// Each points at its entity's hint.
				assert(fp.string.slice(declaration.note) == "make it positive", "fp.string.slice(d.note) == \"make it positive\"");
			}
			diagnose.clear(manager);
		}
		doir.query.Revision verifiedOf(ecrs.registry.EntityId entity) {
			immutable queryEntity = doir.query.find!M(engine, M.Key([entity]));
			return queryEntity == ecrs.registry.invalidEntity ? 0 : ecrs.context.getComponent!(doir.components.query.Verification)(store, queryEntity).revision;
		}

		// The first run visits every Level, in descending id order.
		immutable before = core.atomic.atomicLoad(levelRuns);
		assert(runSystem!Levels(engine), "runSystem!Levels(engine)");
		assert(core.atomic.atomicLoad(levelRuns) == before + 8, "core.atomic.atomicLoad(levelRuns) == before + 8");
		assert(doir.query.find!M(engine, M.Key([outsider])) == ecrs.registry.invalidEntity, "doir.query.find!M(engine, M.Key([outsider])) == ecrs.regi...");
		assert(fp.dynarray.size(manager.diagnostics) == 2, "fp.dynarray.size(manager.diagnostics) == 2");
		assert(fp.string.slice(manager.diagnostics[0].message) == "negative -1", "fp.string.slice(manager.diagnostics[0].message) == \"negat...");
		assert(fp.string.slice(manager.diagnostics[1].message) == "negative -2", "fp.string.slice(manager.diagnostics[1].message) == \"negat...");
		record();

		// Nothing changed: the memos that report are reported again, and the rest are not visited.
		doir.query.beginRevision(engine);
		immutable quiet = verifiedOf(es[5]);
		assert(System!Levels()(engine), "System!Levels()(engine)");
		assert(core.atomic.atomicLoad(levelRuns) == before + 8, "core.atomic.atomicLoad(levelRuns) == before + 8");
		assert(fp.dynarray.size(manager.diagnostics) == 2, "fp.dynarray.size(manager.diagnostics) == 2");
		assert(verifiedOf(es[5]) == quiet, "verifiedOf(es[5]) == quiet");
		assert(verifiedOf(es[0]) == engine.revision, "verifiedOf(es[0]) == engine.revision");
		record();

		// One level changes: only it runs.
		doir.query.beginRevision(engine);
		ecrs.context.getForWriting!Level(store, es[6]).value = -6;
		assert(doir.query.markChanged(engine, es[6]), "doir.query.markChanged(engine, es[6])");
		assert(runSystem!Levels(engine), "runSystem!Levels(engine)");
		assert(core.atomic.atomicLoad(levelRuns) == before + 9, "core.atomic.atomicLoad(levelRuns) == before + 9");
		assert(fp.dynarray.size(manager.diagnostics) == 3, "fp.dynarray.size(manager.diagnostics) == 3");
		assert(verifiedOf(es[5]) == quiet, "verifiedOf(es[5]) == quiet");
		record();

		// One enters, as a commit marks a new entity, and one leaves, its report going with it.
		doir.query.beginRevision(engine);
		immutable entered = doir.core.testing.addEntity(store);
		doir.core.testing.addComponent!Level(store, entered).value = -9;
		assert(doir.query.markChanged(engine, entered), "doir.query.markChanged(engine, entered)");
		assert(ecrs.context.removeComponent!Level(store, es[0]), "ecrs.context.removeComponent!Level(store, es[0])");
		assert(doir.query.markChanged(engine, es[0]), "doir.query.markChanged(engine, es[0])");
		assert(runSystem!Levels(engine), "runSystem!Levels(engine)");
		assert(core.atomic.atomicLoad(levelRuns) == before + 10, "core.atomic.atomicLoad(levelRuns) == before + 10");
		assert(fp.dynarray.size(manager.diagnostics) == 3, "fp.dynarray.size(manager.diagnostics) == 3");
		assert(verifiedOf(es[0]) == 0, "verifiedOf(es[0]) == 0"); // evicted
		record();

		// A change reaching a memo through a query: one that keeps the query's value stops there (early cutoff), one that changes it runs the memo.
		doir.query.beginRevision(engine);
		ecrs.context.getForWriting!Gauge(store, gauge).value = 5;
		assert(doir.query.markChanged(engine, gauge), "doir.query.markChanged(engine, gauge)");
		assert(runSystem!Levels(engine), "runSystem!Levels(engine)");
		assert(core.atomic.atomicLoad(levelRuns) == before + 10, "core.atomic.atomicLoad(levelRuns) == before + 10");
		record();
		doir.query.beginRevision(engine);
		ecrs.context.getForWriting!Gauge(store, gauge).value = -5;
		assert(doir.query.markChanged(engine, gauge), "doir.query.markChanged(engine, gauge)");
		assert(runSystem!Levels(engine), "runSystem!Levels(engine)");
		assert(core.atomic.atomicLoad(levelRuns) == before + 11, "core.atomic.atomicLoad(levelRuns) == before + 11");
		assert(fp.dynarray.size(manager.diagnostics) == 4, "fp.dynarray.size(manager.diagnostics) == 4");
		record();

		// Without reverse edges, or with changes the log dropped unread, it visits the whole domain, and still sees what entered.
		doir.query.beginRevision(engine);
		engine.edgesMissing = true;
		assert(runSystem!Levels(engine), "runSystem!Levels(engine)");
		assert(verifiedOf(es[5]) == engine.revision, "verifiedOf(es[5]) == engine.revision");
		assert(doir.query.buildDependents(engine), "doir.query.buildDependents(engine)");
		record();
		doir.query.beginRevision(engine);
		immutable late = doir.core.testing.addEntity(store);
		doir.core.testing.addComponent!Level(store, late).value = -1;
		foreach (_; 0 .. 2 * ecrs.context.entityCount(store)) assert(doir.query.markChanged(engine, late), "doir.query.markChanged(engine, late)");
		doir.query.beginRevision(engine);
		assert(!doir.query.changesSince(engine, ecrs.context.findSingletonForWriting!(doir.components.query.SystemState!Levels)(*engine.store).cursor).complete, "!doir.query.changesSince(engine, ecrs.context.findSinglet...");
		assert(runSystem!Levels(engine), "runSystem!Levels(engine)");
		assert(verifiedOf(es[5]) == engine.revision, "verifiedOf(es[5]) == engine.revision");
		assert(verifiedOf(late) == engine.revision, "verifiedOf(late) == engine.revision");
		assert(fp.dynarray.size(manager.diagnostics) == 5, "fp.dynarray.size(manager.diagnostics) == 5");
		record();
	}
	// Workers report what one thread does, in the same order.
	assert(fp.string.slice(reports[0]) == fp.string.slice(reports[1]), "fp.string.slice(reports[0]) == fp.string.slice(reports[1])");
}
