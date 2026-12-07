/// Unit tests for `doir.query`.
module doir.query.tests;

version(unittest):


static import bc.gate;
static import bc.monitor;
static import bc.platform;
static import bc.spinlock;
static import bc.spinlock.readerlock;
static import bc.spinlock.striped;
static import bc.thread;
static import bc.threadpool;
static import core.atomic;
static import diagnose;
static import doir.components.query;
static import doir.core.diagnostics;
static import doir.core.positions;
static import doir.core.strings;
static import doir.engine.locations;
import doir.query.execution : beginReading, buildDependents, cycleHint, demandEach, depthHint, endReading, evict, find, query, revalidateStale, upToDate;
import doir.query.runtime : beginRevision, changedAt, changesSince, compact, createEntity, currentQuery, fail, markChanged, markReadersStale, OutputUniqueness, produce, read, recordOutput, renumber, report;
import doir.query.types : beginExclusive, create, defaultDepthLimit, endExclusive, free, initialize, maxThreads, QueryEngine, Revision, validateInvariants;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;
static import ecrs.schedules;
static import ecrs.storage;
static import fp.algorithms;
static import fp.dynarray;
static import fp.hashtable;
static import fp.lifecycle;
static import fp.pointer;
static import fp.string;
static import std.algorithm.sorting;

version(unittest) static import fp.testing;


@nogc nothrow:


version(unittest) {
	static import doir.core.testing;
	static import fp.dynarray;
	static import fp.pointer;

	private shared int runs; // bumped by queries some tests run on several threads

	private struct Amount {
		int value;
	}


	private struct Input {
		alias Key = ecrs.relation.Relation!1;
		alias Value = int;
		static int compute(ref QueryEngine engine, Key key) @nogc nothrow {
			immutable entity = key.related[0];
			core.atomic.atomicOp!"+="(runs, 1);
			if (!read(engine, entity)) return 0;
			return ecrs.context.getComponent!Amount(*engine.store, entity).value;
		}
	}

	private struct IsPositive {
		alias Key = ecrs.relation.Relation!1;
		alias Value = bool;
		static bool compute(ref QueryEngine engine, Key key) @nogc nothrow {
			immutable entity = key.related[0];
			core.atomic.atomicOp!"+="(runs, 1);
			auto amount = query!Input(engine, Input.Key([entity]));
			if (amount is null || (*amount < 0 && !report(engine, entity, diagnose.Kind.warning, "negative", "make it positive"))) return false;
			return *amount > 0;
		}
	}

	private struct Sign {
		alias Key = ecrs.relation.Relation!1;
		alias Value = int;
		static int compute(ref QueryEngine engine, Key key) @nogc nothrow {
			immutable entity = key.related[0];
			core.atomic.atomicOp!"+="(runs, 1);
			auto positive = query!IsPositive(engine, IsPositive.Key([entity]));
			if (positive is null) return 0;
			return *positive ? 1 : -1;
		}
	}

	// Parity warns when the amount is odd, its value staying 0, so whether it reports changes without its value changing.
	private struct Parity {
		alias Key = ecrs.relation.Relation!1;
		alias Value = int;
		static int compute(ref QueryEngine engine, Key key) @nogc nothrow {
			auto amount = query!Input(engine, Input.Key([key.related[0]]));
			if (amount !is null && *amount % 2) cast(void) report(engine, key.related[0], diagnose.Kind.warning, "odd", "make it even"); // a refusal fails this query
			return 0;
		}
	}

	private struct Wrap {
		alias Key = ecrs.relation.Relation!1;
		alias Value = int;
		static int compute(ref QueryEngine engine, Key key) @nogc nothrow {
			auto parity = query!Parity(engine, Parity.Key([key.related[0]]));
			return parity is null ? -1 : *parity;
		}
	}

	private struct Twin {
		alias Key = int;
		alias Value = ecrs.relation.Relation!1;
		static Value compute(ref QueryEngine engine, int key) @nogc nothrow {
			core.atomic.atomicOp!"+="(runs, 1);
			auto entity = createEntity(engine, ecrs.registry.invalidEntity);
			if (entity == ecrs.registry.invalidEntity) return Value.init; // refused, or given up to break a wait cycle
			auto amount = produce!Amount(engine, entity);
			if (amount is null) return Value.init;
			amount.value = key;
			return Value([entity]);
		}
	}

	// Copies the Amount of input `knob` onto an entity it creates, whose id stays the same across re-runs.
	private struct Copy {
		alias Key = ecrs.relation.Relation!1;
		alias Value = ecrs.relation.Relation!1;
		static Value compute(ref QueryEngine engine, Key key) @nogc nothrow {
			immutable knob = key.related[0];
			assert(read(engine, knob), "read(engine, knob)");
			auto entity = createEntity(engine, knob);
			auto amount = produce!Amount(engine, entity);
			assert(entity != ecrs.registry.invalidEntity, "e != ecrs.registry.invalidEntity");
			assert(amount !is null, "amount !is null");
			amount.value = ecrs.context.getComponent!Amount(*engine.store, knob).value;
			return Value([entity]);
		}
	}

	// Writes an Amount it owns through `own`, recording it twice.
	private struct Stamp {
		alias Key = ecrs.relation.Relation!1;
		alias Value = bool;
		static void strip(ref ecrs.context.Context store, ecrs.registry.EntityId entity, size_t component, ecrs.registry.EntityId owner) @nogc nothrow {
			cast(void) component;
			cast(void) owner;
			assert(ecrs.context.removeComponent!Amount(store, entity), "ecrs.context.removeComponent!Amount(store, e)");
		}
		static size_t hash(ref const ecrs.context.Context store, ecrs.registry.EntityId entity, size_t component, ecrs.registry.EntityId owner) @nogc nothrow {
			cast(void) store;
			cast(void) entity;
			cast(void) component;
			cast(void) owner;
			return 0;
		}
		static bool compute(ref QueryEngine engine, Key key) @nogc nothrow {
			immutable entity = key.related[0];
			doir.core.testing.addComponent!Amount(*engine.store, entity).value = 9;
			assert(recordOutput(engine, doir.components.query.Output(ecrs.registry.componentId!Amount(), &strip, &hash, [entity]), OutputUniqueness.shared_), "first shared output recorded");
			assert(recordOutput(engine, doir.components.query.Output(ecrs.registry.componentId!Amount(), &strip, &hash, [entity]), OutputUniqueness.shared_), "duplicate shared output ignored");
			return true;
		}
	}

	// Reads the Amount Copy produced, through Copy, so Copy's produced contents decide whether it re-runs.
	private struct CopiedAmount {
		alias Key = ecrs.relation.Relation!1;
		alias Value = int;
		static int compute(ref QueryEngine engine, Key key) @nogc nothrow {
			immutable knob = key.related[0];
			core.atomic.atomicOp!"+="(runs, 1);
			return ecrs.context.getComponent!Amount(*engine.store, query!Copy(engine, Copy.Key([knob])).related[0]).value;
		}
	}

	private __gshared int live;

	// A value owning a dynarray, counting how many are alive.
	private struct Owned {
		fp.dynarray.DynamicArray!int items;
		void finalize() @nogc nothrow {
			if (items.isNull) return;
			--live;
			fp.dynarray.free(items);
		}
	}

	// Lists the Amount of input `knob` in a value that owns memory.
	private struct Listing {
		alias Key = ecrs.relation.Relation!1;
		alias Value = Owned;
		static Owned compute(ref QueryEngine engine, Key key) @nogc nothrow {
			immutable knob = key.related[0];
			assert(read(engine, knob), "read(engine, knob)");
			Owned value;
			immutable pushed = fp.dynarray.pushBack(value.items, ecrs.context.getComponent!Amount(*engine.store, knob).value);
			assert(pushed, "pushed");
			++live;
			return value;
		}
		static bool valueEqual(ref const Owned first, ref const Owned second) @nogc nothrow {
			return fp.dynarray.slice(first.items) == fp.dynarray.slice(second.items);
		}
	}

	// An alias chain: Resolve(n) follows n - 1 down to 0, and Resolve(-n) loops back to itself through n steps.
	private struct Resolve {
		alias Key = long;
		alias Value = long;
		static long compute(ref QueryEngine engine, long key) @nogc nothrow {
			if (key == 0) return 0;
			if (key == -1) {
				auto back = query!Resolve(engine, -3);
				return back is null ? -1 : *back;
			}
			auto next = query!Resolve(engine, key > 0 ? key - 1 : key + 1);
			return next is null ? -1 : *next;
		}
	}

	// Unsigned(k) needs its own answer: a cycle, reported with an unsigned key.
	private struct Unsigned {
		alias Key = uint;
		alias Value = bool;
		static bool compute(ref QueryEngine engine, uint key) @nogc nothrow { return query!Unsigned(engine, key) is null; }
	}

	// Creates an entity, and reports a refusal of a list of its own through `fail`.
	private struct Spawn {
		alias Key = int;
		alias Value = ecrs.relation.Relation!1;
		static Value compute(ref QueryEngine engine, int key) @nogc nothrow {
			immutable entity = createEntity(engine, ecrs.registry.invalidEntity);
			fp.dynarray.DynamicArray!int list;
			scope(exit) fp.dynarray.free(list);
			if (entity != ecrs.registry.invalidEntity && !fp.dynarray.pushBack(list, key)) fail(engine);
			return Value([entity]);
		}
	}

	// Depth(n), demanded from outside any query at n = 0, runs in frame n and nests down to Depth(3).
	private struct Depth {
		alias Key = size_t;
		alias Value = size_t;
		static size_t compute(ref QueryEngine engine, size_t key) @nogc nothrow {
			assert(ecrs.context.getComponent!(doir.components.query.Claim)(*engine.store, currentQuery(engine)).frame == key, "ecrs.context.getComponent!(doir.components.query.Claim)(*...");
			return key == 3 ? key : *query!Depth(engine, key + 1);
		}
	}

	// Spin(n) demands itself: a cycle whose report names an unsigned key.
	private struct Spin {
		alias Key = uint;
		alias Value = uint;
		static uint compute(ref QueryEngine engine, uint key) @nogc nothrow {
			auto self = query!Spin(engine, key);
			return self is null ? 0 : *self;
		}
	}

	// A labelled graph: node entities carry a label and an ordered child list.
	private struct Node {
		mixin ecrs.relation.Relates!2; // the children
		int label;
		size_t count;
	}

	private struct Pair {
		mixin ecrs.relation.Relates!("a", "b");
	}

	private shared int equalRuns;

	// Structural equivalence over the graph, assuming a pair under comparison equal (S-Struct).
	private struct Equal {
		alias Key = Pair;
		alias Value = bool;
		static bool cycleFallback(ref QueryEngine engine, Pair key) @nogc nothrow {
			cast(void) engine;
			cast(void) key;
			return true;
		}
		static bool compute(ref QueryEngine engine, Pair key) @nogc nothrow {
			core.atomic.atomicOp!"+="(equalRuns, 1);
			if (!read(engine, key.a) || !read(engine, key.b)) return false;
			auto value = ecrs.context.getComponent!Node(*engine.store, key.a), y = ecrs.context.getComponent!Node(*engine.store, key.b);
			if (value.label != y.label || value.count != y.count) return false;
			foreach (i; 0 .. value.count) {
				auto same = query!Equal(engine, Pair([value.related[i], y.related[i]]));
				if (same is null || !*same) return false;
			}
			return true;
		}
	}

	private shared int sharedRuns;

	// What every `Fan` needs: run once however many workers demand it at once, and warning once.
	private struct Shared {
		alias Key = int;
		alias Value = int;
		static int compute(ref QueryEngine engine, int key) @nogc nothrow {
			static import core.atomic;
			cast(void) key;
			core.atomic.atomicOp!"+="(sharedRuns, 1);
			if (!report(engine, ecrs.registry.invalidEntity, diagnose.Kind.warning, "shared", "share less")) return 0;
			return 100;
		}
	}

	// Fan(k) is Shared(0) plus k, warning when k is a multiple of 3, so reports from many demands have an order to keep.
	private struct Fan {
		alias Key = int;
		alias Value = int;
		static int compute(ref QueryEngine engine, int key) @nogc nothrow {
			auto base = query!Shared(engine, 0);
			if (base is null) return 0;
			if (key % 3 == 0) {
				auto text = fp.string.joined("fan ", key);
				if (text.isNull) return 0;
				scope(exit) fp.string.free(text.get);
				if (!report(engine, ecrs.registry.invalidEntity, diagnose.Kind.warning, fp.string.slice(text.get), "fan less")) return 0;
			}
			return *base + key;
		}
	}

	// Ring(k) needs Ring(k + 1 mod 4): demanded together, workers each start on a different part of one cycle.
	private struct Ring {
		alias Key = int;
		alias Value = int;
		static int compute(ref QueryEngine engine, int key) @nogc nothrow {
			auto next = query!Ring(engine, (key + 1) % 4);
			return next is null ? key : *next;
		}
	}

	// The inputs `Wide` reads, `wideReads` to a key, so a batch of them records more reverse edges than one thread applies alone.
	private __gshared const(ecrs.registry.EntityId)[] wideInputs;
	private enum size_t wideReads = 80;
	private shared int wideRuns;

	// Wide(k) sums the Amount of its own `wideReads` inputs.
	private struct Wide {
		alias Key = int;
		alias Value = int;
		static int compute(ref QueryEngine engine, int key) @nogc nothrow {
			static import core.atomic;
			core.atomic.atomicOp!"+="(wideRuns, 1);
			int sum = 0;
			foreach (entity; wideInputs[key * wideReads .. (key + 1) * wideReads]) {
				if (!read(engine, entity)) return 0;
				sum += ecrs.context.getComponent!Amount(*engine.store, entity).value;
			}
			return sum;
		}
	}

	// Claim(e) writes an Amount onto `e` it records as produced, which only the engine's thread may do.
	private struct Claim {
		alias Key = ecrs.relation.Relation!1;
		alias Value = bool;
		static bool compute(ref QueryEngine engine, Key key) @nogc nothrow {
			immutable entity = key.related[0];
			if (!recordOutput(engine, doir.components.query.Output(ecrs.registry.componentId!Amount(), &Stamp.strip, &Stamp.hash, [entity]), OutputUniqueness.unique)) return false;
			// Not through `produce`, so it takes the exclusive section itself, as a query adding a component on its own must.
			beginExclusive(engine);
			doir.core.testing.addComponent!Amount(*engine.store, entity).value = 9;
			endExclusive(engine);
			return true;
		}
	}

	// Refuse(k) meets a refusal of its own when k is 5.
	private struct Refuse {
		alias Key = int;
		alias Value = int;
		static int compute(ref QueryEngine engine, int key) @nogc nothrow {
			if (key == 5) fail(engine);
			return key;
		}
	}

	// Chain(k) needs Chain(k + 1) up to 63, each spinning a while, so workers starting along it wait on one another.
	private struct Chain {
		alias Key = int;
		alias Value = int;
		static int compute(ref QueryEngine engine, int key) @nogc nothrow {
			static import core.atomic;
			shared int spin = 0;
			foreach (i; 0 .. 2000) core.atomic.atomicOp!"+="(spin, 1);
			spin = spin;
			if (key == 63) return 0;
			auto next = query!Chain(engine, key + 1);
			return next is null ? -1 : *next + 1;
		}
	}

	// The messages `manager` holds, joined, for comparing reports.
	private fp.string.String messagesOf(ref diagnose.Manager manager) {
		fp.string.String joined;
		foreach (ref diagnostic; fp.dynarray.slice(manager.diagnostics)) {
			assert(fp.string.concatenate(joined, fp.string.slice(diagnostic.message)), "fp.string.concatenate(joined, fp.string.slice(d.message))");
			assert(fp.string.concatenate(joined, "\n"), "fp.string.concatenate(joined, \"\\n\")");
		}
		return joined;
	}
}

@system unittest { // re-validation, early cutoff and replayed diagnostics
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	diagnose.Manager manager;
	scope(exit) diagnose.free(manager);
	auto engine = create(store);
	scope(exit) free(engine);
	engine.diagnostics = &manager;

	immutable entity = doir.core.testing.addEntity(store);
	doir.core.testing.addComponent!Amount(store, entity).value = 3;
	assert(markChanged(engine, entity), "markChanged(engine, e)");

	// Sign reads IsPositive, which reads Input, which reads e.
	runs = 0;
	assert(*query!Sign(engine, Sign.Key([entity])) == 1, "*query!Sign(engine, Sign.Key([e])) == 1");
	assert(runs == 3, "runs == 3");
	assert(*query!Sign(engine, Sign.Key([entity])) == 1, "*query!Sign(engine, Sign.Key([e])) == 1");
	assert(runs == 3, "runs == 3");

	// Nothing changed: verification re-runs nothing.
	beginRevision(engine);
	assert(*query!Sign(engine, Sign.Key([entity])) == 1, "*query!Sign(engine, Sign.Key([e])) == 1");
	assert(runs == 3, "runs == 3");

	// The input is rewritten unchanged: Input re-runs, and its equal value cuts IsPositive and Sign off.
	beginRevision(engine);
	ecrs.context.getForWriting!Amount(store, entity).value = 3;
	assert(markChanged(engine, entity), "markChanged(engine, e)");
	assert(*query!Sign(engine, Sign.Key([entity])) == 1, "*query!Sign(engine, Sign.Key([e])) == 1");
	assert(runs == 4, "runs == 4");

	// A new positive value: Input and IsPositive re-run, and IsPositive's equal value cuts Sign off.
	beginRevision(engine);
	ecrs.context.getForWriting!Amount(store, entity).value = 5;
	assert(markChanged(engine, entity), "markChanged(engine, e)");
	assert(*query!Sign(engine, Sign.Key([entity])) == 1, "*query!Sign(engine, Sign.Key([e])) == 1");
	assert(runs == 6, "runs == 6");
	assert(fp.dynarray.size(manager.diagnostics) == 0, "fp.dynarray.size(manager.diagnostics) == 0");

	// The answer flips: all three re-run, and IsPositive reports a warning once per revision.
	beginRevision(engine);
	ecrs.context.getForWriting!Amount(store, entity).value = -1;
	assert(markChanged(engine, entity), "markChanged(engine, e)");
	assert(*query!Sign(engine, Sign.Key([entity])) == -1, "*query!Sign(engine, Sign.Key([e])) == -1");
	assert(runs == 9, "runs == 9");
	assert(*query!Sign(engine, Sign.Key([entity])) == -1, "*query!Sign(engine, Sign.Key([e])) == -1");
	assert(fp.dynarray.size(manager.diagnostics) == 1, "fp.dynarray.size(manager.diagnostics) == 1");

	// A reused memo reports the same diagnostic as the run that produced it.
	beginRevision(engine);
	assert(*query!Sign(engine, Sign.Key([entity])) == -1, "*query!Sign(engine, Sign.Key([e])) == -1");
	assert(runs == 9, "runs == 9");
	assert(fp.dynarray.size(manager.diagnostics) == 2, "fp.dynarray.size(manager.diagnostics) == 2");
	assert(fp.string.slice(manager.diagnostics[1].message) == "negative", "fp.string.slice(manager.diagnostics[1].message) == \"negat...");
	assert(manager.diagnostics[1].kind == diagnose.Kind.warning, "manager.diagnostics[1].kind == diagnose.Kind.warning");
	assert(fp.string.slice(manager.diagnostics[1].note) == "make it positive", "fp.string.slice(manager.diagnostics[1].note) == \"make it ..."); // e has no location, so the hint is the note

	// Outside any query a diagnostic goes straight out, with no memo to replay it.
	assert(report(engine, entity, diagnose.Kind.note, "direct", "no fix needed"), "report(engine, e, diagnose.Kind.note, \"direct\", \"no fix n...");
	assert(fp.dynarray.size(manager.diagnostics) == 3, "fp.dynarray.size(manager.diagnostics) == 3");
	assert(fp.string.slice(manager.diagnostics[2].message) == "direct", "fp.string.slice(manager.diagnostics[2].message) == \"direct\"");
	assert(fp.string.slice(manager.diagnostics[2].note) == "no fix needed", "fp.string.slice(manager.diagnostics[2].note) == \"no fix n...");

	// A change is pushed along reverse edges: one to g reaches nothing Sign(e) reads, so Sign(e) is reused without visiting its dependencies.
	beginRevision(engine);
	ecrs.context.getForWriting!Amount(store, entity).value = 2;
	assert(markChanged(engine, entity), "markChanged(engine, e)");
	immutable guard = doir.core.testing.addEntity(store);
	doir.core.testing.addComponent!Amount(store, guard).value = 1;
	assert(markChanged(engine, guard), "markChanged(engine, g)");
	assert(*query!Sign(engine, Sign.Key([entity])) == 1, "*query!Sign(engine, Sign.Key([e])) == 1");
	assert(*query!Sign(engine, Sign.Key([guard])) == 1, "*query!Sign(engine, Sign.Key([g])) == 1");
	immutable input = find!Input(engine, Input.Key([entity]));
	immutable verified = ecrs.context.getComponent!(doir.components.query.Verification)(store, input).revision;
	beginRevision(engine);
	ecrs.context.getForWriting!Amount(store, guard).value = 7;
	assert(markChanged(engine, guard), "markChanged(engine, g)");
	// Settling re-runs Input(g), which IsPositive(g) reads, and IsPositive(g), whose equal answer stops the change before Sign(g).
	immutable before = runs;
	assert(revalidateStale(engine), "revalidateStale(engine)");
	assert(runs == before + 2, "runs == before + 2");
	immutable settled = runs;
	assert(upToDate!Sign(engine, Sign.Key([entity])), "upToDate!Sign(engine, Sign.Key([e]))");
	assert(upToDate!Sign(engine, Sign.Key([guard])), "upToDate!Sign(engine, Sign.Key([g]))");
	assert(*query!Sign(engine, Sign.Key([entity])) == 1, "*query!Sign(engine, Sign.Key([e])) == 1");
	assert(*query!Sign(engine, Sign.Key([guard])) == 1, "*query!Sign(engine, Sign.Key([g])) == 1");
	assert(runs == settled, "runs == settled");
	assert(ecrs.context.getComponent!(doir.components.query.Verification)(store, input).revision == verified, "ecrs.context.getComponent!(doir.components.query.Verifica...");

	// Removing an entity marks what read it, since its id may be handed out again.
	beginRevision(engine);
	markReadersStale(engine, guard);
	assert(ecrs.context.getComponent!(doir.components.query.Verification)(store, find!Input(engine, Input.Key([guard]))).stale, "ecrs.context.getComponent!(doir.components.query.Verifica...");
	assert(*query!Sign(engine, Sign.Key([guard])) == 1, "*query!Sign(engine, Sign.Key([g])) == 1");
	assert(runs == settled, "runs == settled"); // checked again, nothing it read having changed

	// A query that starts or stops reporting without its value changing still reaches its readers, which report what it does.
	immutable handle = doir.core.testing.addEntity(store);
	doir.core.testing.addComponent!Amount(store, handle).value = 2;
	assert(markChanged(engine, handle), "markChanged(engine, h)");
	immutable quiet = fp.dynarray.size(manager.diagnostics);
	assert(*query!Wrap(engine, Wrap.Key([handle])) == 0, "*query!Wrap(engine, Wrap.Key([h])) == 0");
	assert(fp.dynarray.size(manager.diagnostics) == quiet, "fp.dynarray.size(manager.diagnostics) == quiet");
	beginRevision(engine);
	ecrs.context.getForWriting!Amount(store, handle).value = 3;
	assert(markChanged(engine, handle), "markChanged(engine, h)");
	assert(*query!Wrap(engine, Wrap.Key([handle])) == 0, "*query!Wrap(engine, Wrap.Key([h])) == 0");
	assert(fp.dynarray.size(manager.diagnostics) == quiet + 1, "fp.dynarray.size(manager.diagnostics) == quiet + 1");
	assert(fp.string.slice(manager.diagnostics[quiet].message) == "odd", "fp.string.slice(manager.diagnostics[quiet].message) == \"odd\"");
	beginRevision(engine);
	ecrs.context.getForWriting!Amount(store, handle).value = 4;
	assert(markChanged(engine, handle), "markChanged(engine, h)");
	assert(*query!Wrap(engine, Wrap.Key([handle])) == 0, "*query!Wrap(engine, Wrap.Key([h])) == 0");
	assert(fp.dynarray.size(manager.diagnostics) == quiet + 1, "fp.dynarray.size(manager.diagnostics) == quiet + 1");
}

@system unittest { // stable created ids, provenance, ownership and eviction
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto engine = create(store);
	scope(exit) free(engine);

	runs = 0;
	immutable made = query!Twin(engine, 7).related[0];
	assert(ecrs.context.getComponent!Amount(store, made).value == 7, "ecrs.context.getComponent!Amount(store, made).value == 7");
	assert(ecrs.context.getComponent!(doir.components.query.Provenance)(store, made).origin == ecrs.registry.invalidEntity, "ecrs.context.getComponent!(doir.components.query.Provenan...");

	// Evicting removes what the query produced and created, and the next demand re-runs it.
	evict!Twin(engine, 7);
	assert(!ecrs.context.hasComponent!Amount(store, made), "!ecrs.context.hasComponent!Amount(store, made)");
	immutable remade = query!Twin(engine, 7).related[0];
	assert(runs == 2, "runs == 2");
	assert(ecrs.context.getComponent!Amount(store, remade).value == 7, "ecrs.context.getComponent!Amount(store, remade).value == 7");

	// A re-run hands back the same created entity, so the value compares equal.
	beginRevision(engine);
	const int key = 7;
	immutable queryEntity = find!Twin(engine, key);
	assert(ecrs.context.addComponent!(doir.components.query.InCycle)(store, queryEntity) !is null, "ecrs.context.addComponent!(doir.components.query.InCycle)..."); // re-run, not re-validated
	immutable before = changedAt(engine, queryEntity);
	assert(query!Twin(engine, 7).related[0] == remade, "query!Twin(engine, 7).related[0] == remade");
	assert(changedAt(engine, queryEntity) == before, "changedAt(engine, q) == before");

	// A re-run that writes the same contents is cut off; one with the same value but different contents is a change.
	immutable knob = doir.core.testing.addEntity(store);
	doir.core.testing.addComponent!Amount(store, knob).value = 1;
	assert(markChanged(engine, knob), "markChanged(engine, knob)");
	runs = 0;
	assert(*query!CopiedAmount(engine, CopiedAmount.Key([knob])) == 1, "*query!CopiedAmount(engine, CopiedAmount.Key([knob])) == 1");
	immutable copy = query!Copy(engine, Copy.Key([knob])).related[0];
	assert(ecrs.context.getComponent!(doir.components.query.Provenance)(store, copy).origin == knob, "ecrs.context.getComponent!(doir.components.query.Provenan...");
	beginRevision(engine);
	assert(markChanged(engine, knob), "markChanged(engine, knob)");
	assert(*query!CopiedAmount(engine, CopiedAmount.Key([knob])) == 1, "*query!CopiedAmount(engine, CopiedAmount.Key([knob])) == 1");
	assert(runs == 1, "runs == 1");
	beginRevision(engine);
	ecrs.context.getForWriting!Amount(store, knob).value = 2;
	assert(markChanged(engine, knob), "markChanged(engine, knob)");
	assert(*query!CopiedAmount(engine, CopiedAmount.Key([knob])) == 2, "*query!CopiedAmount(engine, CopiedAmount.Key([knob])) == 2");
	assert(query!Copy(engine, Copy.Key([knob])).related[0] == copy, "query!Copy(engine, Copy.Key([knob])).related[0] == copy");
	assert(runs == 2, "runs == 2");

	// A component recorded twice in one run is owned once, and stripped when the query is evicted.
	immutable stamped = doir.core.testing.addEntity(store);
	assert(*query!Stamp(engine, Stamp.Key([stamped])), "*query!Stamp(engine, Stamp.Key([stamped]))");
	assert(ecrs.context.getComponent!Amount(store, stamped).value == 9, "ecrs.context.getComponent!Amount(store, stamped).value == 9");
	immutable stamp = find!Stamp(engine, Stamp.Key([stamped]));
	assert(fp.dynarray.size(ecrs.context.getComponent!(doir.components.query.Outputs)(store, stamp).items) == 1, "fp.dynarray.size(ecrs.context.getComponent!(doir.componen...");
	evict!Stamp(engine, Stamp.Key([stamped]));
	assert(!ecrs.context.hasComponent!Amount(store, stamped), "!ecrs.context.hasComponent!Amount(store, stamped)");

	// A value owning memory is freed when a re-run replaces it, when a re-run's equal value is dropped, and on eviction.
	live = 0;
	immutable listed = doir.core.testing.addEntity(store);
	doir.core.testing.addComponent!Amount(store, listed).value = 3;
	assert(fp.dynarray.slice(query!Listing(engine, Listing.Key([listed])).items) == [3], "fp.dynarray.slice(query!Listing(engine, Listing.Key([list...");
	beginRevision(engine);
	assert(markChanged(engine, listed), "markChanged(engine, listed)");
	assert(fp.dynarray.slice(query!Listing(engine, Listing.Key([listed])).items) == [3], "fp.dynarray.slice(query!Listing(engine, Listing.Key([list...");
	assert(live == 1, "live == 1");
	beginRevision(engine);
	ecrs.context.getForWriting!Amount(store, listed).value = 4;
	assert(markChanged(engine, listed), "markChanged(engine, listed)");
	assert(fp.dynarray.slice(query!Listing(engine, Listing.Key([listed])).items) == [4], "fp.dynarray.slice(query!Listing(engine, Listing.Key([list...");
	assert(live == 1, "live == 1");
	evict!Listing(engine, Listing.Key([listed]));
	assert(live == 0, "live == 0");
}

@system unittest { // a renumbering rewrites query entities, their keys and their dependencies
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto engine = create(store);
	scope(exit) free(engine);

	immutable spare = doir.core.testing.addEntity(store);
	immutable entity = doir.core.testing.addEntity(store);
	doir.core.testing.addComponent!Amount(store, entity).value = 1;
	assert(markChanged(engine, entity), "markChanged(engine, e)");
	runs = 0;
	assert(*query!Sign(engine, Sign.Key([entity])) == 1, "*query!Sign(engine, Sign.Key([e])) == 1");
	assert(runs == 3, "runs == 3");
	assert(ecrs.context.removeEntity(store, spare), "ecrs.context.removeEntity(store, spare)");
	assert(compact(engine), "compact(engine)");

	// Every answer is unchanged up to the permutation, and found by its rewritten key without re-running.
	immutable moved = cast(ecrs.registry.EntityId)(entity - 1);
	assert(ecrs.context.getComponent!Amount(store, moved).value == 1, "ecrs.context.getComponent!Amount(store, moved).value == 1");
	assert(*query!Sign(engine, Sign.Key([moved])) == 1, "*query!Sign(engine, Sign.Key([moved])) == 1");
	assert(*query!IsPositive(engine, IsPositive.Key([moved])), "*query!IsPositive(engine, IsPositive.Key([moved]))");
	assert(runs == 3, "runs == 3");
	beginRevision(engine);
	assert(*query!Sign(engine, Sign.Key([moved])) == 1, "*query!Sign(engine, Sign.Key([moved])) == 1");
	assert(runs == 3, "runs == 3");

	// A change to the moved input still reaches its readers.
	beginRevision(engine);
	ecrs.context.getForWriting!Amount(store, moved).value = -2;
	assert(markChanged(engine, moved), "markChanged(engine, moved)");
	assert(*query!Sign(engine, Sign.Key([moved])) == -1, "*query!Sign(engine, Sign.Key([moved])) == -1");
	assert(runs == 6, "runs == 6");

	// An explicit order rewrites a value holding an entity id, and its key still finds it without a re-run.
	runs = 0;
	immutable made = query!Twin(engine, 5).related[0];
	immutable count = fp.dynarray.size(store.indexTable);
	fp.dynarray.DynamicArray!size_t order;
	scope(exit) fp.dynarray.free(order);
	foreach (i; 0 .. count) assert(fp.dynarray.pushBack(order, i == 0 ? 0 : count - i), "fp.dynarray.pushBack(order, i == 0 ? 0 : n - i)");
	assert(renumber(engine, fp.dynarray.slice(order)), "renumber(engine, fp.dynarray.slice(order))");
	immutable renamed = cast(ecrs.registry.EntityId) (count - made);
	assert(query!Twin(engine, 5).related[0] == renamed, "query!Twin(engine, 5).related[0] == renamed");
	assert(runs == 1, "runs == 1");
	assert(ecrs.context.getComponent!Amount(store, renamed).value == 5, "ecrs.context.getComponent!Amount(store, renamed).value == 5");

	// A read of an entity a compaction freed becomes `ecrs.registry.invalidEntity`, which neither path that builds reverse edges gives a reader.
	immutable doomed = doir.core.testing.addEntity(store);
	doir.core.testing.addComponent!Amount(store, doomed).value = 3;
	assert(markChanged(engine, doomed), "markChanged(engine, doomed)");
	assert(*query!Sign(engine, Sign.Key([doomed])) == 1, "*query!Sign(engine, Sign.Key([doomed])) == 1");
	assert(ecrs.context.removeEntity(store, doomed), "ecrs.context.removeEntity(store, doomed)");
	assert(compact(engine), "compact(engine)");
	assert(buildDependents(engine), "buildDependents(engine)");
	assert(!ecrs.context.hasComponent!(doir.components.query.ReadBy)(store, ecrs.registry.invalidEntity), "!ecrs.context.hasComponent!(doir.components.query.ReadBy)...");

	// A query entity removed before a compaction leaves a dead index entry, which the next demand at its key reuses.
	assert(*query!Resolve(engine, 0) == 0, "*query!Resolve(engine, 0) == 0");
	assert(ecrs.context.removeEntity(store, find!Resolve(engine, 0)), "ecrs.context.removeEntity(store, find!Resolve(engine, 0))");
	assert(compact(engine), "compact(engine)");
	assert(find!Resolve(engine, 0) == ecrs.registry.invalidEntity, "find!Resolve(engine, 0) == ecrs.registry.invalidEntity");
	assert(*query!Resolve(engine, 0) == 0, "*query!Resolve(engine, 0) == 0");
	assert(find!Resolve(engine, 0) != ecrs.registry.invalidEntity, "find!Resolve(engine, 0) != ecrs.registry.invalidEntity");

	{
		// A query entity never reuses a removed input's id, or readers still listing it would run the new query.
		auto other = ecrs.context.create();
		scope(exit) ecrs.context.free(other);
		auto engine2 = create(other);
		scope(exit) free(engine2);
		immutable input = doir.core.testing.addEntity(other);
		doir.core.testing.addComponent!Amount(other, input).value = 1;
		assert(markChanged(engine2, input), "markChanged(engine2, input)");
		assert(*query!Input(engine2, Input.Key([input])) == 1, "*query!Input(engine2, Input.Key([input])) == 1");
		assert(*query!Resolve(engine2, 0) == 0, "*query!Resolve(engine2, 0) == 0");
		assert(ecrs.context.removeEntity(other, input), "ecrs.context.removeEntity(other, input)");
		assert(*query!Resolve(engine2, 1) == 0, "*query!Resolve(engine2, 1) == 0");
		assert(!ecrs.context.hasComponent!(doir.components.query.Hooks)(other, input), "!ecrs.context.hasComponent!(doir.components.query.Hooks)(...");
	}
}

@system unittest { // a thread moving among more engines than it remembers takes its own owner id again on each, never running out
	enum size_t engines = 6;
	ecrs.context.Context[engines] stores;
	QueryEngine[engines] each;
	foreach (i; 0 .. engines) {
		stores[i] = ecrs.context.create();
		each[i] = create(stores[i]);
	}
	scope(exit) foreach (i; 0 .. engines) {
		free(each[i]);
		ecrs.context.free(stores[i]);
	}
	foreach (round; 0 .. 2 * maxThreads)
		foreach (i; 0 .. engines) assert(*query!Resolve(each[i], 0) == 0, "*query!Resolve(each[i], 0) == 0");
	foreach (i; 0 .. engines) assert(each[i].ownerIdsIssued == 1, "each[i].ownerIdsIssued == 1");
}

@system unittest { // cycles: reported chains, deep chains and the depth limit
	static assert(defaultDepthLimit >= 1024, "IL-Chain: an implementation follows a chain of at least 1024 answers");
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	diagnose.Manager manager;
	scope(exit) diagnose.free(manager);
	auto engine = create(store);
	scope(exit) free(engine);
	engine.diagnostics = &manager;

	// Resolve(-1) -> Resolve(-3) -> Resolve(-2) -> Resolve(-1) is a cycle, reported with its chain.
	assert(*query!Resolve(engine, -1) == -1, "*query!Resolve(engine, -1) == -1");
	assert(fp.dynarray.size(manager.diagnostics) == 1, "fp.dynarray.size(manager.diagnostics) == 1");
	assert(fp.string.slice(manager.diagnostics[0].message)
		== "Q-Cycle: a query needs its own answer: Resolve(-1) -> Resolve(-3) -> Resolve(-2) -> Resolve(-1)", "fp.string.slice(manager.diagnostics[0].message) == \"...");
	assert(fp.string.slice(manager.diagnostics[0].note) == cycleHint, "fp.string.slice(manager.diagnostics[0].note) == cycleHint");
	assert(ecrs.context.hasComponent!(doir.components.query.InCycle)(store, find!Resolve(engine, -1)), "ecrs.context.hasComponent!(doir.components.query.InCycle)...");

	// The cycle is reported again by its memo in a later revision, which re-runs rather than re-validates.
	beginRevision(engine);
	assert(*query!Resolve(engine, -1) == -1, "*query!Resolve(engine, -1) == -1");
	assert(fp.dynarray.size(manager.diagnostics) == 2, "fp.dynarray.size(manager.diagnostics) == 2");
	assert(fp.string.slice(manager.diagnostics[1].note) == cycleHint, "fp.string.slice(manager.diagnostics[1].note) == cycleHint");

	// An unsigned key is reported as one.
	assert(*query!Spin(engine, 7) == 0, "*query!Spin(engine, 7) == 0");
	assert(fp.string.slice(manager.diagnostics[2].message) == "Q-Cycle: a query needs its own answer: Spin(7) -> Spin(7)", "fp.string.slice(manager.diagnostics[2].message) == \"Q-Cyc...");
	assert(fp.string.slice(manager.diagnostics[2].note) == cycleHint, "fp.string.slice(manager.diagnostics[2].note) == cycleHint");

	// Each running query is marked with its frame, and only while it runs.
	assert(*query!Depth(engine, 0) == 3, "*query!Depth(engine, 0) == 3");
	foreach (k; 0 .. 4) assert(ecrs.context.getComponent!(doir.components.query.Claim)(store, find!Depth(engine, k)).owner == 0, "ecrs.context.getComponent!(doir.components.query.Cla...");

	// A chain within the depth limit resolves; one past it is reported instead of overflowing the stack.
	diagnose.clear(manager);
	assert(*query!Resolve(engine, defaultDepthLimit - 8) == 0, "*query!Resolve(engine, defaultDepthLimit - 8) == 0");
	assert(fp.dynarray.size(manager.diagnostics) == 0, "fp.dynarray.size(manager.diagnostics) == 0");
	assert(ecrs.context.getComponent!(doir.components.query.Claim)(store, find!Resolve(engine, defaultDepthLimit - 8)).owner == 0, "ecrs.context.getComponent!(doir.components.query.Claim)(s...");
	engine.depthLimit = 64;
	assert(*query!Resolve(engine, 2 * defaultDepthLimit) == -1, "*query!Resolve(engine, 2 * defaultDepthLimit) == -1");
	assert(fp.dynarray.size(manager.diagnostics) == 1, "fp.dynarray.size(manager.diagnostics) == 1");
	enum prefix = "IL-Chain: queries nest deeper than the limit of 64 at Resolve(";
	assert(fp.string.slice(manager.diagnostics[0].message)[0 .. prefix.length] == prefix, "fp.string.slice(manager.diagnostics[0].message)[0 .. pref...");
	assert(fp.string.slice(manager.diagnostics[0].note) == depthHint, "fp.string.slice(manager.diagnostics[0].note) == depthHint");

	// An unsigned key is described as one.
	diagnose.clear(manager);
	assert(*query!Unsigned(engine, 3), "*query!Unsigned(engine, 3)");
	assert(fp.string.slice(manager.diagnostics[0].message) == "Q-Cycle: a query needs its own answer: Unsigned(3) -> Unsigned(3)", "fp.string.slice(manager.diagnostics[0].message) == \"Q-Cyc...");
	assert(fp.string.slice(manager.diagnostics[0].note) == cycleHint, "fp.string.slice(manager.diagnostics[0].note) == cycleHint");
}

@system unittest { // cycle fallbacks: coinductive equality, and reset of provisional answers
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto engine = create(store);
	scope(exit) free(engine);

	ecrs.registry.EntityId node(int label) {
		immutable entity = doir.core.testing.addEntity(store);
		doir.core.testing.addComponent!Node(store, entity).label = label;
		return entity;
	}
	void link(ecrs.registry.EntityId entity, ecrs.registry.EntityId first, ecrs.registry.EntityId second = ecrs.registry.invalidEntity) {
		auto count = &ecrs.context.getForWriting!Node(store, entity);
		count.related[0] = first;
		count.related[1] = second;
		count.count = second == ecrs.registry.invalidEntity ? 1 : 2;
	}

	// x -> x and y -> z -> y, all labelled 1: equal, as a recursive type is to its unrolling (TF-Self).
	immutable value = node(1), y = node(1), z = node(1);
	link(value, value);
	link(y, z);
	link(z, y);
	assert(*query!Equal(engine, Pair([value, y])), "*query!Equal(engine, Pair([x, y]))");
	assert(!ecrs.context.hasComponent!(doir.components.query.ProvisionalOn)(store, find!Equal(engine, Pair([value, z]))), "!ecrs.context.hasComponent!(doir.components.query.Provisi...");

	// A = [A, X], B = [B', Y], B' = [B, X], X != Y. Equal(A, B') answers true resting on Equal(A, B), which fails.
	immutable leafX = node(2), leafY = node(3);
	immutable first = node(1), second = node(1), b2 = node(1);
	link(leafX, leafX);
	link(leafY, leafY);
	link(first, first, leafX);
	link(second, b2, leafY);
	link(b2, second, leafX);
	assert(!*query!Equal(engine, Pair([first, second])), "!*query!Equal(engine, Pair([a, b]))");
	immutable provisional = find!Equal(engine, Pair([first, b2]));
	assert(ecrs.context.getComponent!(doir.components.query.Verification)(store, provisional).revision == 0, "ecrs.context.getComponent!(doir.components.query.Verifica..."); // reset, keeping no value
	equalRuns = 0;
	assert(!*query!Equal(engine, Pair([first, b2])), "!*query!Equal(engine, Pair([a, b2]))");
	assert(equalRuns == 1, "equalRuns == 1");

	// Nested fallbacks: Equal(E, F) rests on Equal(C, D), which rests on Equal(A', B'), so a held fallback hands E, F down to it.
	immutable a3 = node(1), b3 = node(1), c = node(1), diagnostic = node(1), entity = node(1), f = node(1);
	link(c, entity, a3);
	link(diagnostic, f, b3);
	link(entity, c);
	link(f, diagnostic);
	link(a3, c);
	link(b3, diagnostic);
	assert(*query!Equal(engine, Pair([a3, b3])), "*query!Equal(engine, Pair([a3, b3]))");
	assert(*query!Equal(engine, Pair([c, diagnostic])), "*query!Equal(engine, Pair([c, d]))");
	assert(*query!Equal(engine, Pair([entity, f])), "*query!Equal(engine, Pair([e, f]))");
	assert(!ecrs.context.hasComponent!(doir.components.query.ProvisionalOn)(store, find!Equal(engine, Pair([c, diagnostic]))), "!ecrs.context.hasComponent!(doir.components.query.Provisi...");
	assert(!ecrs.context.hasComponent!(doir.components.query.ProvisionalOn)(store, find!Equal(engine, Pair([entity, f]))), "!ecrs.context.hasComponent!(doir.components.query.Provisi...");
}

@system unittest { // a refused allocation fails every running query, which memoizes nothing and runs again on its next demand
	// Each step runs with the allocator granting n allocations, for every n until one lets every step finish.
	bool finished = false;
	for (size_t count = 0; !finished; ++count) {
		assert(count < 1000, "n < 1000");
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		diagnose.Manager manager;
		scope(exit) diagnose.free(manager);
		auto engine = create(store);
		scope(exit) free(engine);
		engine.diagnostics = &manager;
		immutable entity = doir.core.testing.addEntity(store);
		doir.core.testing.addComponent!Amount(store, entity).value = -2;
		assert(markChanged(engine, entity), "markChanged(engine, e)");
		bool refused = false;

		// Runs `demand`, which answers true, or false only on a refused allocation.
		bool rationed(scope bool delegate() @nogc nothrow demand) {
			auto previous = fp.testing.limitAllocations(count);
			immutable answered = demand();
			fp.testing.restoreAllocator(previous);
			assert(answered || engine.refused, "answered || engine.refused");
			refused |= engine.refused;
			engine.refused = false;
			return answered;
		}

		// Nested fallbacks: moving E, F down to the lower head can be refused too.
		// It runs first, so every budget meets the same allocations.
		immutable a3 = doir.core.testing.addEntity(store), b3 = doir.core.testing.addEntity(store), c3 = doir.core.testing.addEntity(store);
		immutable d3 = doir.core.testing.addEntity(store), e3 = doir.core.testing.addEntity(store), f3 = doir.core.testing.addEntity(store);
		doir.core.testing.addComponent!Node(store, c3) = Node([e3, a3], 1, 2);
		doir.core.testing.addComponent!Node(store, d3) = Node([f3, b3], 1, 2);
		doir.core.testing.addComponent!Node(store, e3) = Node([c3, ecrs.registry.invalidEntity], 1, 1);
		doir.core.testing.addComponent!Node(store, f3) = Node([d3, ecrs.registry.invalidEntity], 1, 1);
		doir.core.testing.addComponent!Node(store, a3) = Node([c3, ecrs.registry.invalidEntity], 1, 1);
		doir.core.testing.addComponent!Node(store, b3) = Node([d3, ecrs.registry.invalidEntity], 1, 1);
		cast(void) rationed(() => query!Equal(engine, Pair([a3, b3])) !is null);
		assert(*query!Equal(engine, Pair([a3, b3])), "*query!Equal(engine, Pair([a3, b3]))");
		assert(*query!Equal(engine, Pair([e3, f3])), "*query!Equal(engine, Pair([e3, f3]))");

		// A null answer means the run failed, and a value means it is right; either way the next demand answers right.
		void step(int expected) {
			auto previous = fp.testing.limitAllocations(count);
			auto sign = query!Sign(engine, Sign.Key([entity]));
			immutable answer = sign is null ? 0 : *sign;
			fp.testing.restoreAllocator(previous);
			assert(sign is null ? engine.refused : answer == expected, "sign is null ? engine.refused : answer == expected");
			refused |= engine.refused;
			engine.refused = false;
			assert(*query!Sign(engine, Sign.Key([entity])) == expected, "*query!Sign(engine, Sign.Key([e])) == expected");
		}
		step(-1);

		// Re-validation and re-execution after an input change.
		beginRevision(engine);
		ecrs.context.getForWriting!Amount(store, entity).value = 5;
		assert(markChanged(engine, entity), "markChanged(engine, e)");
		step(1);

		// Cycle fallbacks: a failed head discards the provisional answers resting on it.
		immutable leafX = doir.core.testing.addEntity(store), leafY = doir.core.testing.addEntity(store);
		immutable first = doir.core.testing.addEntity(store), second = doir.core.testing.addEntity(store), b2 = doir.core.testing.addEntity(store);
		doir.core.testing.addComponent!Node(store, leafX) = Node([leafX, ecrs.registry.invalidEntity], 2, 1);
		doir.core.testing.addComponent!Node(store, leafY) = Node([leafY, ecrs.registry.invalidEntity], 3, 1);
		doir.core.testing.addComponent!Node(store, first) = Node([first, leafX], 1, 2);
		doir.core.testing.addComponent!Node(store, second) = Node([b2, leafY], 1, 2);
		doir.core.testing.addComponent!Node(store, b2) = Node([second, leafX], 1, 2);
		auto previous = fp.testing.limitAllocations(count);
		auto same = query!Equal(engine, Pair([first, second]));
		immutable answer = same is null || *same;
		fp.testing.restoreAllocator(previous);
		assert(same is null ? engine.refused : !answer, "same is null ? engine.refused : !answer");
		refused |= engine.refused;
		engine.refused = false;
		assert(!*query!Equal(engine, Pair([first, second])), "!*query!Equal(engine, Pair([a, b]))");
		assert(!*query!Equal(engine, Pair([first, b2])), "!*query!Equal(engine, Pair([a, b2]))");

		// Created entities, a query's own refusals (`fail`), and the reports of cycles and of the depth limit.
		cast(void) rationed(() => query!Spawn(engine, 1) !is null);
		assert(query!Spawn(engine, 1).related[0] != ecrs.registry.invalidEntity, "query!Spawn(engine, 1).related[0] != ecrs.registry.invali...");
		cast(void) rationed(() => query!Resolve(engine, -1) !is null);
		assert(*query!Resolve(engine, -1) == -1, "*query!Resolve(engine, -1) == -1");
		cast(void) rationed(() => query!Unsigned(engine, 3) !is null);
		assert(*query!Unsigned(engine, 3), "*query!Unsigned(engine, 3)");
		engine.depthLimit = 4;
		cast(void) rationed(() => query!Resolve(engine, 8) !is null);
		assert(*query!Resolve(engine, 8) == -1, "*query!Resolve(engine, 8) == -1");
		engine.depthLimit = defaultDepthLimit;

		// After a renumbering the index is stale; a lookup that cannot rehash it searches it instead, allocating nothing.
		immutable spare = doir.core.testing.addEntity(store);
		assert(ecrs.context.swapEntities(store, entity, spare), "ecrs.context.swapEntities(store, e, spare)");
		previous = fp.testing.limitAllocations(0);
		auto moved = query!Sign(engine, Sign.Key([spare]));
		fp.testing.restoreAllocator(previous);
		assert(moved !is null, "moved !is null");
		assert(*moved == 1, "*moved == 1");
		assert(!engine.refused, "!engine.refused");
		finished = !refused;
	}
}

@system unittest { // demands on many threads: a shared query runs once, reports keep serial order, any thread may add, produce and create, and cycles resolve
	static import bc.threadpool;
	static import core.atomic;
	auto pool = bc.threadpool.create(4);
	assert(pool !is null, "pool !is null");
	scope(exit) bc.threadpool.free(pool);
	int[64] keys;
	foreach (i, ref k; keys) k = cast(int) i;
	immutable int[4] ring = [0, 1, 2, 3];

	// The same demands on one thread, for the reports a batch must match.
	auto serialStore = ecrs.context.create();
	scope(exit) ecrs.context.free(serialStore);
	diagnose.Manager serialManager;
	scope(exit) diagnose.free(serialManager);
	auto serial = create(serialStore);
	scope(exit) free(serial);
	serial.diagnostics = &serialManager;
	foreach (k; keys) assert(query!Fan(serial, k) !is null, "query!Fan(serial, k) !is null");
	foreach (k; ring) cast(void) query!Ring(serial, k);
	auto expected = messagesOf(serialManager);
	scope(exit) fp.string.free(expected);

	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	diagnose.Manager manager;
	scope(exit) diagnose.free(manager);
	auto engine = create(store);
	scope(exit) free(engine);
	engine.diagnostics = &manager;
	engine.workers = pool;
	core.atomic.atomicStore(sharedRuns, 0);
	// Shared's query entity does not exist yet: the first worker to need it adds it.
	assert(demandEach!Fan(engine, keys[]), "demandEach!Fan(engine, keys[])");
	assert(core.atomic.atomicLoad(sharedRuns) == 1, "core.atomic.atomicLoad(sharedRuns) == 1");
	foreach (k; keys) assert(*query!Fan(engine, k) == 100 + k, "*query!Fan(engine, k) == 100 + k");
	// A cycle across workers is found by the waits it closes and left to the serial pass, which reports it as one thread would (Q-Cycle).
	assert(demandEach!Ring(engine, ring[]), "demandEach!Ring(engine, ring[])");
	auto reported = messagesOf(manager);
	scope(exit) fp.string.free(reported);
	assert(fp.string.slice(reported) == fp.string.slice(expected), "fp.string.slice(reported) == fp.string.slice(expected)");
	assert(fp.dynarray.size(manager.diagnostics) == 1 + 22 + 1, "fp.dynarray.size(manager.diagnostics) == 1 + 22 + 1"); // Shared, Fan of each multiple of 3, the cycle

	// Nothing changed: the workers re-validate, and the withheld reports come out in the same order.
	diagnose.clear(manager);
	beginRevision(engine);
	assert(demandEach!Fan(engine, keys[]), "demandEach!Fan(engine, keys[])");
	assert(core.atomic.atomicLoad(sharedRuns) == 1, "core.atomic.atomicLoad(sharedRuns) == 1");
	assert(fp.dynarray.size(manager.diagnostics) == 1 + 22, "fp.dynarray.size(manager.diagnostics) == 1 + 22");
	assert(fp.string.slice(manager.diagnostics[0].message) == "shared", "fp.string.slice(manager.diagnostics[0].message) == \"shared\"");
	assert(fp.string.slice(manager.diagnostics[1].message) == "fan 0", "fp.string.slice(manager.diagnostics[1].message) == \"fan 0\"");

	// Twin produces and creates, which workers do in the exclusive section.
	assert(demandEach!Twin(engine, keys[0 .. 8]), "demandEach!Twin(engine, keys[0 .. 8])");
	foreach (k; keys[0 .. 8]) {
		assert(ecrs.context.getComponent!Amount(store, query!Twin(engine, k).related[0]).value == k, "ecrs.context.getComponent!Amount(store, query!Twin(engine...");
		assert(fp.dynarray.size(ecrs.context.getComponent!(doir.components.query.CreatedEntities)(store, find!Twin(engine, k)).related) == 1, "fp.dynarray.size(ecrs.context.getComponent!(doir.componen...");
	}

	// Claim produces without creating, adding its component itself.
	ecrs.registry.EntityId[4] claimed;
	foreach (ref entity; claimed) entity = doir.core.testing.addEntity(store);
	ecrs.relation.Relation!1[4] claims;
	foreach (i, entity; claimed) claims[i] = Claim.Key([entity]);
	assert(demandEach!Claim(engine, claims[]), "demandEach!Claim(engine, claims[])");
	foreach (entity; claimed) assert(ecrs.context.getComponent!Amount(store, entity).value == 9, "ecrs.context.getComponent!Amount(store, e).value == 9");

	// A refusal a query meets on a worker fails the batch, as it would on this thread.
	assert(!demandEach!Refuse(engine, keys[0 .. 8]), "!demandEach!Refuse(engine, keys[0 .. 8])");
	assert(engine.refused, "engine.refused");
	engine.refused = false;
	assert(demandEach!Refuse(engine, keys[0 .. 5]), "demandEach!Refuse(engine, keys[0 .. 5])");
	assert(*query!Refuse(engine, 4) == 4, "*query!Refuse(engine, 4) == 4");

	// Workers starting along one chain wait on the workers ahead; past the depth limit a worker leaves the demand to the serial pass.
	foreach (limit; [defaultDepthLimit, 2]) {
		auto chainStore = ecrs.context.create();
		scope(exit) ecrs.context.free(chainStore);
		diagnose.Manager chainManager;
		scope(exit) diagnose.free(chainManager);
		auto chain = create(chainStore);
		scope(exit) free(chain);
		chain.workers = pool;
		chain.diagnostics = &chainManager;
		chain.depthLimit = limit;
		assert(demandEach!Chain(chain, keys[]), "demandEach!Chain(chain, keys[])");
		assert(limit != defaultDepthLimit || (*query!Chain(chain, 0) == 63 && fp.dynarray.size(chainManager.diagnostics) == 0), "limit != defaultDepthLimit || (*query!Chain(chain, 0) == ...");
	}

	// Enough reverse edges are applied, and later built, shared among the workers; either way an edit re-runs only what read it.
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) inputs;
	scope(exit) fp.dynarray.free(inputs);
	foreach (deferred; [false, true]) {
		auto wideStore = ecrs.context.create();
		scope(exit) ecrs.context.free(wideStore);
		auto wide = create(wideStore);
		scope(exit) free(wide);
		wide.workers = pool;
		wide.edgesMissing = deferred;
		if (!inputs.isNull) fp.dynarray.clear(inputs);
		foreach (i; 0 .. keys.length * wideReads) {
			immutable entity = doir.core.testing.addEntity(wideStore);
			doir.core.testing.addComponent!Amount(wideStore, entity).value = 1;
			assert(fp.dynarray.pushBack(inputs, entity), "fp.dynarray.pushBack(inputs, e)");
		}
		wideInputs = fp.dynarray.slice(inputs);
		assert(demandEach!Wide(wide, keys[]), "demandEach!Wide(wide, keys[])");
		assert(*query!Wide(wide, 3) == wideReads, "*query!Wide(wide, 3) == wideReads");

		// An unrelated change re-runs no Wide: with edges, none is reached; without, each finds its reads unchanged.
		immutable unrelated = doir.core.testing.addEntity(wideStore);
		beginRevision(wide);
		assert(markChanged(wide, unrelated), "markChanged(wide, unrelated)");
		core.atomic.atomicStore(wideRuns, 0);
		assert(demandEach!Wide(wide, keys[]), "demandEach!Wide(wide, keys[])");
		assert(core.atomic.atomicLoad(wideRuns) == 0, "core.atomic.atomicLoad(wideRuns) == 0");

		// A second build replaces the edges the first made.
		foreach (build; 0 .. deferred ? 2 : 0) {
			assert(buildDependents(wide), "buildDependents succeeded");
			assert(!wide.edgesMissing, "edges are present after rebuild");
		}
		foreach (k; keys) assert(fp.dynarray.size(ecrs.context.getComponent!(doir.components.query.ReadBy)(wideStore, inputs[k * wideReads]).related) == 1, "fp.dynarray.size(ecrs.context.getComponent!(doir.com...");
		beginRevision(wide);
		ecrs.context.getForWriting!Amount(wideStore, inputs[5 * wideReads]).value = 2;
		assert(markChanged(wide, inputs[5 * wideReads]), "markChanged(wide, inputs[5 * wideReads])");
		assert(demandEach!Wide(wide, keys[]), "demandEach!Wide(wide, keys[])");
		assert(core.atomic.atomicLoad(wideRuns) == 1, "core.atomic.atomicLoad(wideRuns) == 1");
		assert(*query!Wide(wide, 5) == wideReads + 1, "*query!Wide(wide, 5) == wideReads + 1");
	}

	// A refused allocation building the edges on workers leaves them missing; one recording them on a worker drops them, to be built later.
	for (size_t budget = 0;; ++budget) {
		auto wideStore = ecrs.context.create();
		scope(exit) ecrs.context.free(wideStore);
		auto wide = create(wideStore);
		scope(exit) free(wide);
		wide.workers = pool;
		foreach (i; 0 .. keys.length * wideReads) {
			immutable entity = doir.core.testing.addEntity(wideStore);
			doir.core.testing.addComponent!Amount(wideStore, entity).value = 1;
			inputs[i] = entity;
		}
		wideInputs = fp.dynarray.slice(inputs);
		auto allocator = fp.testing.limitAllocations(budget);
		immutable ran = demandEach!Wide(wide, keys[]);
		fp.testing.restoreAllocator(allocator);
		if (!ran) wide.refused = false;
		immutable recorded = !wide.edgesMissing;
		wide.edgesMissing = true;
		assert(demandEach!Wide(wide, keys[]), "demandEach!Wide(wide, keys[])");
		allocator = fp.testing.limitAllocations(budget);
		immutable built = buildDependents(wide);
		fp.testing.restoreAllocator(allocator);
		assert(built != wide.edgesMissing, "built != wide.edgesMissing");
		if (ran && recorded && built) break;
	}

	// A refused allocation anywhere in a batch fails it; the next demand finishes it.
	for (size_t budget = 0;; ++budget) {
		auto rationedStore = ecrs.context.create();
		scope(exit) ecrs.context.free(rationedStore);
		auto rationed = create(rationedStore);
		scope(exit) free(rationed);
		rationed.workers = pool;
		auto allocator = fp.testing.limitAllocations(budget);
		immutable ran = demandEach!Fan(rationed, keys[]);
		fp.testing.restoreAllocator(allocator);
		if (!ran) {
			assert(rationed.refused, "rationed.refused");
		}
		rationed.refused = false;
		assert(demandEach!Fan(rationed, keys[]), "demandEach!Fan(rationed, keys[])");
		foreach (k; keys) assert(*query!Fan(rationed, k) == 100 + k, "*query!Fan(rationed, k) == 100 + k");
		if (ran) break;
	}

	// Worker threads demand concurrently; reading the store between demands requires the shared section.
	static bool twin(ref QueryEngine engine, ref int key) @nogc nothrow {
		beginReading(engine);
		scope(exit) endReading(engine);
		auto made = query!Twin(engine, key);
		return made !is null && ecrs.context.getComponent!Amount(*engine.store, made.related[0]).value == key;
	}
	static bool enterRing(ref QueryEngine engine, ref int key) @nogc nothrow {
		return query!Ring(engine, key) !is null;
	}
	static bool equal(ref QueryEngine engine, ref Pair key) @nogc nothrow {
		auto same = query!Equal(engine, key);
		return same !is null && *same;
	}
	foreach (attempt; 0 .. 16) {
		auto anyStore = ecrs.context.create();
		scope(exit) ecrs.context.free(anyStore);
		diagnose.Manager anyManager;
		scope(exit) diagnose.free(anyManager);
		auto any = create(anyStore);
		scope(exit) free(any);
		any.diagnostics = &anyManager;

		// Every thread adds query entities, and produces and creates in the exclusive section; each query still runs once.
		assert(ecrs.schedules.parallel!twin(any, pool, keys[]), "ecrs.schedules.parallel!twin(any, pool, keys[])");
		assert(!any.refused, "!any.refused");
		foreach (k; keys) assert(fp.dynarray.size(ecrs.context.getComponent!(doir.components.query.CreatedEntities)(anyStore, find!Twin(any, k)).related) == 1, "fp.dynarray.size(ecrs.context.getComponent!(doir.com...");

		// Four threads entering a ring at four places wait in a loop; one gives up, and the ring is reported once (Q-Cycle).
		int[4] entries = [0, 1, 2, 3];
		assert(ecrs.schedules.parallel!enterRing(any, pool, entries[]), "ecrs.schedules.parallel!enterRing(any, pool, entries[])");
		assert(!any.refused, "!any.refused");
		assert(fp.dynarray.size(anyManager.diagnostics) == 1, "fp.dynarray.size(anyManager.diagnostics) == 1");
		foreach (k; entries) assert(*query!Ring(any, k) == *query!Ring(any, 0), "*query!Ring(any, k) == *query!Ring(any, 0)");

		// Coinductive comparisons from several threads, whose provisional answers rest on other threads' running queries (S-Struct).
		ecrs.registry.EntityId[6] count;
		foreach (ref entity; count) entity = doir.core.testing.addEntity(anyStore);
		doir.core.testing.addComponent!Node(anyStore, count[2]) = Node([count[4], count[0]], 1, 2);
		doir.core.testing.addComponent!Node(anyStore, count[3]) = Node([count[5], count[1]], 1, 2);
		doir.core.testing.addComponent!Node(anyStore, count[4]) = Node([count[2], ecrs.registry.invalidEntity], 1, 1);
		doir.core.testing.addComponent!Node(anyStore, count[5]) = Node([count[3], ecrs.registry.invalidEntity], 1, 1);
		doir.core.testing.addComponent!Node(anyStore, count[0]) = Node([count[2], ecrs.registry.invalidEntity], 1, 1);
		doir.core.testing.addComponent!Node(anyStore, count[1]) = Node([count[3], ecrs.registry.invalidEntity], 1, 1);
		Pair[6] pairs = [Pair([count[0], count[1]]), Pair([count[2], count[3]]), Pair([count[4], count[5]]), Pair([count[1], count[0]]), Pair([count[3], count[2]]), Pair([count[5], count[4]])];
		assert(ecrs.schedules.parallel!equal(any, pool, pairs[]), "ecrs.schedules.parallel!equal(any, pool, pairs[])");
		assert(!any.refused, "!any.refused");
	}
}
