/// Core-profile `std`, checked comptime memory, live `std.os`, and native-vs-emulated float parity verification runner (`roadmap.md` Phase 10): test tooling, not library API.
/// Loads `reference/compiler.doir`, `doir.core.machine`, and `std/standard.doir` (pasting `standard.emulated.doir` and `standard.os.doir`) from disk, and runs every check on `doir-core`'s baked-in portable Mizu VM.
///
///     doir-core-std-suite [--prelude directory]
///     doir-core-std-suite [--prelude directory] --float-parity cases.txt
module std_suite;

static import diagnose;
static import doir.core.components.ast;
static import doir.core.components.semantics;
static import doir.core.components.source;
static import doir.core.comptime;
static import doir.core.evaluation;
static import doir.core.folding;
static import doir.core.jit;
static import doir.core.machine;
static import doir.core.parse;
static import doir.core.paste;
static import doir.core.positions;
static import doir.core.semantics;
static import doir.core.strings;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.io;
static import fp.io.directory;
static import fp.io.file;
static import fp.string;
static import fp.string.numbers;

@nogc nothrow:


// --- shared prelude and evaluation harness -----------------------------------

private struct SuitePrelude {
	fp.string.String compilerPath;
	fp.string.String standardPath;
}

private struct SuiteWorld {
	ecrs.context.Context store;
	doir.core.strings.Strings strings;
	doir.core.positions.Positions positions;
	doir.core.evaluation.Evaluation evaluation;
	doir.core.comptime.ComptimeRunner runner;
	ecrs.registry.EntityId root = ecrs.registry.invalidEntity;
	bool evaluated = false;
	size_t errorCount = 0;
}

private void freeWorld(ref SuiteWorld world) {
	doir.core.comptime.free(world.runner);
	doir.core.evaluation.free(world.evaluation);
	doir.core.positions.free(world.positions);
	doir.core.strings.free(world.strings);
	ecrs.context.free(world.store);
}

private fp.string.String preludeFile(const(char)[] argv0, const(char)[] directory, const(char)[] name) {
	fp.string.String path;
	if (directory !is null) {
		if (fp.string.concatenate(path, directory)
			&& (directory.length == 0 || directory[$ - 1] == '/' || fp.string.concatenate(path, "/"))
			&& fp.string.concatenate(path, name))
			return path;
	} else {
		size_t end = argv0.length;
		while (end > 0 && argv0[end - 1] != '/' && argv0[end - 1] != '\\') --end;
		if (fp.string.concatenate(path, argv0[0 .. end]) && fp.string.concatenate(path, "../../") && fp.string.concatenate(path, name))
			return path;
	}
	fp.string.free(path);
	return fp.string.String.init;
}

private ecrs.registry.EntityId addLevelText(ref doir.core.evaluation.Evaluation evaluation, const(char)[] path, fp.string.String text) {
	auto parsed = doir.core.parse.parse(*evaluation.store, *evaluation.strings, *evaluation.positions, fp.string.slice(text));
	if (parsed.isNull || !doir.core.evaluation.addFile(evaluation, parsed.get.root, path, text)) {
		fp.string.free(text);
		return ecrs.registry.invalidEntity;
	}
	if (!doir.core.evaluation.addLevel(evaluation, parsed.get.root) || !doir.core.paste.pasteFiles(evaluation, parsed.get.root))
		return ecrs.registry.invalidEntity;
	return parsed.get.root;
}

private bool addPreludeLevels(ref doir.core.evaluation.Evaluation evaluation, ref const SuitePrelude prelude) {
	auto standard = fp.io.readFile(fp.string.slice(prelude.standardPath));
	auto compiler = fp.io.readFile(fp.string.slice(prelude.compilerPath));
	auto machine = fp.string.clone(doir.core.machine.source);
	if (standard.isNull || compiler.isNull || machine.isNull) {
		if (!standard.isNull) fp.string.free(standard.get);
		if (!compiler.isNull) fp.string.free(compiler.get);
		if (!machine.isNull) fp.string.free(machine.get);
		return false;
	}
	return addLevelText(evaluation, fp.string.slice(prelude.standardPath), standard.get) != ecrs.registry.invalidEntity
		&& addLevelText(evaluation, "machine (T-Intrinsic)", machine.get) != ecrs.registry.invalidEntity
		&& addLevelText(evaluation, fp.string.slice(prelude.compilerPath), compiler.get) != ecrs.registry.invalidEntity;
}

private bool initAndEvaluate(
	ref SuiteWorld world,
	ref const SuitePrelude prelude,
	const(char)[] source,
	doir.core.comptime.ComptimeHost host,
	double timeoutSeconds = 5.0,
) {
	world.store = ecrs.context.create();
	world.evaluation = doir.core.evaluation.Evaluation(&world.store, &world.strings, &world.positions);
	world.runner.host = host;
	world.runner.timeout = timeoutSeconds;
	doir.core.comptime.installComptimeHook(world.evaluation, world.runner);
	auto cloned = fp.string.clone(source);
	if (cloned.isNull) return false;
	world.root = addLevelText(world.evaluation, "std_suite.doir", cloned.get);
	if (world.root == ecrs.registry.invalidEntity || !addPreludeLevels(world.evaluation, prelude)) return false;
	world.evaluation.program = world.root;
	auto levels = fp.dynarray.slice(world.evaluation.levels);
	foreach_reverse (level; levels[1 .. $])
		cast(void) doir.core.evaluation.evaluateFile!((ref state, entry) => doir.core.semantics.evaluate(state, entry, null))(world.evaluation, level);
	world.evaluation.pendingAt = ecrs.registry.invalidEntity;
	world.evaluated = doir.core.evaluation.evaluateFile!((ref state, entry) => doir.core.semantics.evaluate(state, entry, null))(world.evaluation, world.root);
	world.errorCount = 0;
	foreach (ref item; fp.dynarray.slice(world.evaluation.diagnostics))
		if (item.kind == diagnose.Kind.error) ++world.errorCount;
	return true;
}

private bool lookupComptimeBits(ref SuiteWorld world, const(char)[] name, ref ulong bits) {
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(world.store, world.root);
	if (block is null) return false;
	immutable wanted = doir.core.strings.intern(world.strings, name);
	foreach (entry; fp.dynarray.slice(block.related)) {
		const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(world.store, entry);
		if (named is null || named.value != wanted) continue;
		const folded = doir.core.folding.valueOf(world.evaluation, entry);
		if (folded.isNull) return false;
		bits = folded.get.bits;
		return true;
	}
	return false;
}

private bool hasDiagnostic(ref const SuiteWorld world, diagnose.Kind kind, const(char)[] needle) {
	foreach (ref item; fp.dynarray.slice(world.evaluation.diagnostics)) {
		if (item.kind != kind) continue;
		if (needle.length == 0 || fp.string.contains(fp.string.slice(item.message), needle)) return true;
	}
	return false;
}

private void dumpDiagnostics(ref const SuiteWorld world, const(char)[] label) {
	cast(void) fp.io.print(fp.io.Console.error, "std_suite FAIL [", label, "]:\n");
	foreach (ref item; fp.dynarray.slice(world.evaluation.diagnostics))
		cast(void) fp.io.print(fp.io.Console.error, "  ", fp.string.slice(item.message), "; ", fp.string.slice(item.hint), "\n");
}

private bool expectBinding(ref SuiteWorld world, const(char)[] label, const(char)[] name, ulong expected) {
	ulong actual;
	actual = 0;
	if (!lookupComptimeBits(world, name, actual) || actual != expected) {
		cast(void) fp.io.print(fp.io.Console.error, "std_suite FAIL [", label, "]: ", name, " was ", actual, ", expected ", expected, "\n");
		dumpDiagnostics(world, label);
		return false;
	}
	return true;
}

private const(char)[] hostLabel(doir.core.comptime.ComptimeHost host) {
	return host == doir.core.comptime.ComptimeHost.jit ? "jit" : "mizu";
}


// --- suite 1: reflection, numeric queries, limits, and C-Stage ---------------

private enum reflectionSource =
	"pair : type = {\n\ta : std.u8\n\tb : std.numbers.u32\n}\n"
	~ "packed_pair : type = {\n\ta : std.u8\n\tb : std.numbers.u32\n}\n"
	~ "_ : type = std.types.packed(packed_pair)\n"
	~ "u_pair : type = {\n\ta : std.u8\n\tb : std.numbers.u32\n}\n"
	~ "_ : type = std.types.union(u_pair)\n"
	~ "five : std.pointer_sized = 5\n"
	~ "arr_t : type = std.types.array(std.numbers.u16, five)\n"
	~ "ptr_t : type = std.types.pointer(std.numbers.u32)\n"
	~ "fn_t : type = (x: std.numbers.u16, y: std.numbers.u32) -> std.numbers.u64\n"
	~ "pair_size : std.pointer_sized = std.types.size_bits(pair)\n"
	~ "pair_align : std.pointer_sized = std.types.align_bits(pair)\n"
	~ "pair_stride : std.pointer_sized = std.types.stride_bits(pair)\n"
	~ "pair_fields : std.u1 = std.types.has_fields(pair)\n"
	~ "packed_size : std.pointer_sized = std.types.size_bits(packed_pair)\n"
	~ "packed_flag : std.u1 = std.types.is_packed(packed_pair)\n"
	~ "union_size : std.pointer_sized = std.types.size_bits(u_pair)\n"
	~ "union_flag : std.u1 = std.types.is_union(u_pair)\n"
	~ "arr_flag : std.u1 = std.types.is_array(arr_t)\n"
	~ "arr_len : std.pointer_sized = std.types.array_size(arr_t)\n"
	~ "arr_elem : type = std.types.element(arr_t)\n"
	~ "arr_same : std.u1 = std.types.is_same_type(arr_elem, std.numbers.u16)\n"
	~ "ptr_flag : std.u1 = std.types.is_pointer(ptr_t)\n"
	~ "ptr_elem : type = std.types.pointed_to_type(ptr_t)\n"
	~ "ptr_same : std.u1 = std.types.is_same_type(ptr_elem, std.numbers.u32)\n"
	~ "pair_e : std.meta.entity = std.meta.entity_of(pair)\n"
	~ "fcount : std.pointer_sized = std.meta.types.field_count(pair_e)\n"
	~ "one : std.pointer_sized = 1\n"
	~ "field_b : std.meta.entity = std.meta.types.field(pair_e, one)\n"
	~ "field_b_off : std.pointer_sized = std.meta.types.field_offset_bits(pair_e, field_b)\n"
	~ "field_b_ty : type = std.types.field_type(pair, one)\n"
	~ "field_b_same : std.u1 = std.types.is_same_type(field_b_ty, std.numbers.u32)\n"
	~ "fn_e : std.meta.entity = std.meta.entity_of(fn_t)\n"
	~ "pcount : std.pointer_sized = std.meta.parameter_count(fn_e)\n"
	~ "ret_e : std.meta.entity = std.meta.return_type(fn_e)\n"
	~ "ret_t : type = std.meta.from_entity(ret_e)\n"
	~ "ret_same : std.u1 = std.types.is_same_type(ret_t, std.numbers.u64)\n"
	~ "is_int : std.u1 = std.numbers.is_integer(std.numbers.i32)\n"
	~ "is_sgn : std.u1 = std.numbers.is_signed(std.numbers.i32)\n"
	~ "is_usgn : std.u1 = std.numbers.is_unsigned(std.numbers.u32)\n"
	~ "is_flt : std.u1 = std.numbers.is_float(std.numbers.f64)\n"
	~ "min_i8 : std.numbers.i8 = std.numbers.min_value(std.numbers.i8)\n"
	~ "max_i8 : std.numbers.i8 = std.numbers.max_value(std.numbers.i8)\n"
	~ "max_u16 : std.numbers.u16 = std.numbers.max_value(std.numbers.u16)\n"
	~ "bits_i32 : std.pointer_sized = std.numbers.bits_excluding_sign(std.numbers.i32)\n"
	~ "bits_u32 : std.pointer_sized = std.numbers.bits_excluding_sign(std.numbers.u32)\n"
	~ "w64 : std.pointer_sized = 64\n"
	~ "w80 : std.pointer_sized = 80\n"
	~ "w128 : std.pointer_sized = 128\n"
	~ "w256 : std.pointer_sized = 256\n"
	~ "w32 : std.pointer_sized = 32\n"
	~ "w16 : std.pointer_sized = 16\n"
	~ "t1 : std.u1 = 1\n"
	~ "f0 : std.u1 = 0\n"
	~ "avail_i64 : std.u1 = std.numbers.integer_available(w64, t1)\n"
	~ "avail_u128 : std.u1 = std.numbers.integer_available(w128, f0)\n"
	~ "avail_u256 : std.u1 = std.numbers.integer_available(w256, f0)\n"
	~ "avail_f32 : std.u1 = std.numbers.float_available(w32)\n"
	~ "avail_f16 : std.u1 = std.numbers.float_available(w16)\n"
	~ "avail_bf16 : std.u1 = std.numbers.bfloat_available(w16)\n"
	~ "avail_f80 : std.u1 = std.numbers.float_available(w80)\n"
	~ "avail_f128 : std.u1 = std.numbers.float_available(w128)\n"
	~ "nan_v : std.numbers.f64 = std.numbers.not_a_number(std.numbers.f64)\n"
	~ "inf_v : std.numbers.f64 = std.numbers.infinity(std.numbers.f64)\n"
	~ "nan_ok : std.u1 = std.is_not_a_number(nan_v)\n"
	~ "inf_ok : std.u1 = std.is_infinite(inf_v)\n"
	~ "four_f : std.numbers.f64 = 4.0\n"
	~ "root_f : std.numbers.f64 = std.square_root(four_f)\n"
	~ "root_bits : std.numbers.u64 = std.reinterpret_bits(root_f)\n"
	~ "stage_ct : std.u1 = std.is_comptime_evaluation()\n"
	~ "c42 : std.numbers.u64 = 42\n"
	~ "kept_ct : std.numbers.u64 = std.comptime_to_runtime_if_needed(c42)\n"
	~ "runtime_stage : () -> std.numbers.u64 = {\n"
	~ "\tst : std.u1 = std.is_comptime_evaluation()\n"
	~ "\tval : std.numbers.u64 = std.comptime_to_runtime_if_needed(c42)\n"
	~ "\tst64 : std.numbers.u64 = std.numbers.widen(st)\n"
	~ "\tst_rt : std.numbers.u64 = std.comptime_to_runtime_if_needed(st64)\n"
	~ "\tout : std.numbers.u64 = std.integer.add(val, st_rt)\n"
	~ "\t_ : _ = std.return(out)\n"
	~ "}\n";

private bool checkReflectionHost(ref const SuitePrelude prelude, doir.core.comptime.ComptimeHost host) {
	SuiteWorld world;
	scope(exit) freeWorld(world);
	const label = hostLabel(host);
	if (!initAndEvaluate(world, prelude, reflectionSource, host) || world.errorCount != 0) {
		dumpDiagnostics(world, label);
		return false;
	}
	bool passed = true;
	passed &= expectBinding(world, label, "pair_size", 64);
	passed &= expectBinding(world, label, "pair_align", 32);
	passed &= expectBinding(world, label, "pair_stride", 64);
	passed &= expectBinding(world, label, "pair_fields", 1);
	passed &= expectBinding(world, label, "packed_size", 40);
	passed &= expectBinding(world, label, "packed_flag", 1);
	passed &= expectBinding(world, label, "union_size", 32);
	passed &= expectBinding(world, label, "union_flag", 1);
	passed &= expectBinding(world, label, "arr_flag", 1);
	passed &= expectBinding(world, label, "arr_len", 5);
	passed &= expectBinding(world, label, "arr_same", 1);
	passed &= expectBinding(world, label, "ptr_flag", 1);
	passed &= expectBinding(world, label, "ptr_same", 1);
	passed &= expectBinding(world, label, "fcount", 2);
	passed &= expectBinding(world, label, "field_b_off", 32);
	passed &= expectBinding(world, label, "field_b_same", 1);
	passed &= expectBinding(world, label, "pcount", 2);
	passed &= expectBinding(world, label, "ret_same", 1);
	passed &= expectBinding(world, label, "is_int", 1);
	passed &= expectBinding(world, label, "is_sgn", 1);
	passed &= expectBinding(world, label, "is_usgn", 1);
	passed &= expectBinding(world, label, "is_flt", 1);
	passed &= expectBinding(world, label, "min_i8", 0x80);
	passed &= expectBinding(world, label, "max_i8", 0x7F);
	passed &= expectBinding(world, label, "max_u16", 0xFFFF);
	passed &= expectBinding(world, label, "bits_i32", 31);
	passed &= expectBinding(world, label, "bits_u32", 32);
	passed &= expectBinding(world, label, "avail_i64", 1);
	passed &= expectBinding(world, label, "avail_u128", 1);
	passed &= expectBinding(world, label, "avail_u256", 0);
	passed &= expectBinding(world, label, "avail_f32", 1);
	passed &= expectBinding(world, label, "avail_f16", 1);
	passed &= expectBinding(world, label, "avail_bf16", 1);
	passed &= expectBinding(world, label, "avail_f80", 1);
	passed &= expectBinding(world, label, "avail_f128", 0);
	passed &= expectBinding(world, label, "nan_ok", 1);
	passed &= expectBinding(world, label, "inf_ok", 1);
	passed &= expectBinding(world, label, "root_bits", 0x4000_0000_0000_0000UL);
	passed &= expectBinding(world, label, "stage_ct", 1);
	passed &= expectBinding(world, label, "kept_ct", 42);
	if (!passed) return false;
	return checkRuntimeStageCall(world, host);
}

private bool checkRuntimeStageCall(ref SuiteWorld world, doir.core.comptime.ComptimeHost host) {
	auto jit = doir.core.jit.create(world.evaluation);
	scope(exit) doir.core.jit.free(jit);
	ulong runtimeResult;
	runtimeResult = 0;
	if (!doir.core.jit.call(jit, "runtime_stage", null, runtimeResult) || runtimeResult != 42) {
		cast(void) fp.io.print(fp.io.Console.error, "std_suite FAIL [runtime_stage/", hostLabel(host), "]: got ", runtimeResult, ", expected 42 (is_comptime_evaluation==0)\n");
		dumpDiagnostics(world, "runtime_stage");
		return false;
	}
	return true;
}


// --- suite 2: attributes, source locations, and diagnostics ------------------

private bool checkAttributesAndDiagnosticsHost(ref const SuitePrelude prelude, doir.core.comptime.ComptimeHost host) {
	enum okSource =
		"record : type = {\n\ta : std.u8\n}\n"
		~ "marker : type = {}\n"
		~ "before_mark : std.u1 = std.attributes.has(record, marker)\n"
		~ "_ : marker = std.attributes.mark(record, marker)\n"
		~ "after_mark : std.u1 = std.attributes.has(record, marker)\n"
		~ "id_marker : std.pointer_sized = std.attributes.id_of_type(marker)\n"
		~ "id_marker_again : std.pointer_sized = std.attributes.id_of_type(marker)\n"
		~ "same_id : std.u1 = std.integer.is_equal(id_marker, id_marker_again)\n"
		~ "tag_name : std.c_string = \"custom_tag\"\n"
		~ "id_name_a : std.pointer_sized = std.attributes.id_of_name(tag_name)\n"
		~ "id_name_b : std.pointer_sized = std.attributes.id_of_name(tag_name)\n"
		~ "same_name_id : std.u1 = std.integer.is_equal(id_name_a, id_name_b)\n"
		~ "rec_e : std.meta.entity = std.meta.entity_of(record)\n"
		~ "loc : std.meta.source_location.location = std.meta.source_location.get(rec_e)\n"
		~ "sline : std.pointer_sized = std.meta.source_location.start_line(loc)\n"
		~ "scol : std.pointer_sized = std.meta.source_location.start_column(loc)\n"
		~ "info_msg : std.c_string = \"suite info notice\"\n"
		~ "warn_msg : std.c_string = \"suite warning notice\"\n"
		~ "empty_help : std.c_string = \"\"\n"
		~ "_ : void = std.diagnostics.info(info_msg, empty_help, loc)\n"
		~ "_ : void = std.diagnostics.warning(warn_msg, empty_help, loc)\n";
	SuiteWorld world;
	scope(exit) freeWorld(world);
	const label = hostLabel(host);
	if (!initAndEvaluate(world, prelude, okSource, host) || world.errorCount != 0) {
		dumpDiagnostics(world, label);
		return false;
	}
	immutable passed = expectBinding(world, label, "before_mark", 0)
		&& expectBinding(world, label, "after_mark", 1)
		&& expectBinding(world, label, "same_id", 1)
		&& expectBinding(world, label, "same_name_id", 1)
		&& expectBinding(world, label, "sline", 1)
		&& expectBinding(world, label, "scol", 1)
		&& hasDiagnostic(world, diagnose.Kind.info, "suite info notice")
		&& hasDiagnostic(world, diagnose.Kind.warning, "suite warning notice");
	if (!passed) return false;
	enum errSource =
		"x : std.u8 = 1\n"
		~ "e : std.meta.entity = std.meta.entity_of(x)\n"
		~ "loc : std.meta.source_location.location = std.meta.source_location.get(e)\n"
		~ "msg : std.c_string = \"DG-Report: suite error\"\n"
		~ "empty : std.c_string = \"\"\n"
		~ "_ : void = std.diagnostics.error(msg, empty, loc)\n";
	SuiteWorld errWorld;
	scope(exit) freeWorld(errWorld);
	return initAndEvaluate(errWorld, prelude, errSource, host)
		&& errWorld.errorCount == 1
		&& hasDiagnostic(errWorld, diagnose.Kind.error, "DG-Report: suite error");
}


// --- suite 3: checked comptime memory, limits, and safety traps --------------

private bool expectTrap(
	ref const SuitePrelude prelude,
	doir.core.comptime.ComptimeHost host,
	const(char)[] name,
	const(char)[] source,
	const(char)[] expectedTag,
	double timeoutSeconds = 5.0,
) {
	SuiteWorld world;
	scope(exit) freeWorld(world);
	if (!initAndEvaluate(world, prelude, source, host, timeoutSeconds)) return false;
	if (world.errorCount == 0 || !hasDiagnostic(world, diagnose.Kind.error, expectedTag)) {
		cast(void) fp.io.print(fp.io.Console.error, "std_suite FAIL [", name, "/", hostLabel(host), "]: expected diagnostic containing `", expectedTag, "`\n");
		dumpDiagnostics(world, name);
		return false;
	}
	return true;
}

private bool checkComptimeMemoryValid(ref const SuitePrelude prelude, doir.core.comptime.ComptimeHost host) {
	enum validSource =
		"hello_lit : std.byte_pointer = \"DOIR\"\n"
		~ "hello_ro : std.byte_pointer = std.static.allocate_read_only(hello_lit)\n"
		~ "compute : () -> std.numbers.u64 = {\n"
		~ "\tsize_c : std.pointer_sized = 16\n"
		~ "\talign_c : std.pointer_sized = 8\n"
		~ "\tsize_r : std.pointer_sized = std.comptime_to_runtime(size_c)\n"
		~ "\talign_r : std.pointer_sized = std.comptime_to_runtime(align_c)\n"
		~ "\tmem : std.byte_pointer = std.os.heap.allocate(size_r, align_r)\n"
		~ "\tu64_ptr : type = std.types.pointer(std.numbers.u64)\n"
		~ "\tp : u64_ptr = std.reinterpret_bits(mem)\n"
		~ "\tv1_c : std.numbers.u64 = 100\n"
		~ "\tv1 : std.numbers.u64 = std.comptime_to_runtime(v1_c)\n"
		~ "\t_ : std.numbers.u64 = std.pointers.store(p, v1)\n"
		~ "\tnew_sz_c : std.pointer_sized = 32\n"
		~ "\tnew_sz_r : std.pointer_sized = std.comptime_to_runtime(new_sz_c)\n"
		~ "\tmem2 : std.byte_pointer = std.os.heap.reallocate(mem, new_sz_r, align_r)\n"
		~ "\tp2 : u64_ptr = std.reinterpret_bits(mem2)\n"
		~ "\tloaded : std.numbers.u64 = std.pointers.load(p2)\n"
		~ "\t_ : void = std.os.heap.free(mem2)\n"
		~ "\tslot : u64_ptr = std.stack.allocate(std.numbers.u64)\n"
		~ "\tv2_c : std.numbers.u64 = 23\n"
		~ "\tv2 : std.numbers.u64 = std.comptime_to_runtime(v2_c)\n"
		~ "\t_ : std.numbers.u64 = std.pointers.store(slot, v2)\n"
		~ "\tfrom_stack : std.numbers.u64 = std.pointers.load(slot)\n"
		~ "\tro_rt : std.byte_pointer = std.comptime_to_runtime(hello_ro)\n"
		~ "\tfirst_byte : std.u8 = std.pointers.load(ro_rt)\n"
		~ "\tfirst_u64 : std.numbers.u64 = std.numbers.widen(first_byte)\n"
		~ "\ts1 : std.numbers.u64 = std.integer.add(loaded, from_stack)\n"
		~ "\ts2 : std.numbers.u64 = std.integer.add(s1, first_u64)\n"
		~ "\t_ : _ = std.return(s2)\n"
		~ "}\n"
		~ "total : std.numbers.u64 = compute()\n";
	SuiteWorld world;
	scope(exit) freeWorld(world);
	if (!initAndEvaluate(world, prelude, validSource, host) || world.errorCount != 0) {
		dumpDiagnostics(world, hostLabel(host));
		return false;
	}
	return expectBinding(world, hostLabel(host), "total", 100 + 23 + cast(ulong) 'D');
}

private bool checkComptimeTrapsHost(ref const SuitePrelude prelude, doir.core.comptime.ComptimeHost host) {
	if (!checkComptimeMemoryValid(prelude, host)) return false;
	enum uafSource =
		"bad : () -> std.numbers.u64 = {\n"
		~ "\ts_c : std.pointer_sized = 8\n"
		~ "\ts_r : std.pointer_sized = std.comptime_to_runtime(s_c)\n"
		~ "\tm : std.byte_pointer = std.os.heap.allocate(s_r, s_r)\n"
		~ "\t_ : void = std.os.heap.free(m)\n"
		~ "\tb : std.u8 = std.pointers.load(m)\n"
		~ "\tw : std.numbers.u64 = std.numbers.widen(b)\n"
		~ "\t_ : _ = std.return(w)\n"
		~ "}\n"
		~ "r : std.numbers.u64 = bad()\n";
	enum oobSource =
		"bad : () -> std.numbers.u64 = {\n"
		~ "\ts_c : std.pointer_sized = 8\n"
		~ "\to_c : std.pointer_difference = 16\n"
		~ "\ts_r : std.pointer_sized = std.comptime_to_runtime(s_c)\n"
		~ "\to_r : std.pointer_difference = std.comptime_to_runtime(o_c)\n"
		~ "\tm : std.byte_pointer = std.os.heap.allocate(s_r, s_r)\n"
		~ "\tbad_p : std.byte_pointer = std.pointers.offset(m, o_r)\n"
		~ "\tb : std.u8 = std.pointers.load(bad_p)\n"
		~ "\tw : std.numbers.u64 = std.numbers.widen(b)\n"
		~ "\t_ : _ = std.return(w)\n"
		~ "}\n"
		~ "r : std.numbers.u64 = bad()\n";
	enum roWriteSource =
		"ro_lit : std.byte_pointer = \"const\"\n"
		~ "ro_slot : std.byte_pointer = std.static.allocate_read_only(ro_lit)\n"
		~ "bad : () -> std.numbers.u64 = {\n"
		~ "\tp : std.byte_pointer = std.comptime_to_runtime(ro_slot)\n"
		~ "\tx_c : std.u8 = 65\n"
		~ "\tx : std.u8 = std.comptime_to_runtime(x_c)\n"
		~ "\t_ : std.u8 = std.pointers.store(p, x)\n"
		~ "\tz_c : std.numbers.u64 = 0\n"
		~ "\tz : std.numbers.u64 = std.comptime_to_runtime(z_c)\n"
		~ "\t_ : _ = std.return(z)\n"
		~ "}\n"
		~ "r : std.numbers.u64 = bad()\n";
	enum danglingStackSource =
		"u64_ptr : type = std.types.pointer(std.numbers.u64)\n"
		~ "leak_stack : () -> u64_ptr = {\n"
		~ "\ts : u64_ptr = std.stack.allocate(std.numbers.u64)\n"
		~ "\t_ : _ = std.return(s)\n"
		~ "}\n"
		~ "bad : () -> std.numbers.u64 = {\n"
		~ "\tp : u64_ptr = leak_stack()\n"
		~ "\tv : std.numbers.u64 = std.pointers.load(p)\n"
		~ "\t_ : _ = std.return(v)\n"
		~ "}\n"
		~ "r : std.numbers.u64 = bad()\n";
	return expectTrap(prelude, host, "uaf", uafSource, "MEM-")
		&& expectTrap(prelude, host, "oob", oobSource, "MEM-")
		&& expectTrap(prelude, host, "ro-write", roWriteSource, "MEM-")
		&& expectTrap(prelude, host, "dangling-stack", danglingStackSource, "MEM-")
		&& checkComptimeBudgetAndUbTraps(prelude, host);
}

private bool checkComptimeBudgetAndUbTraps(ref const SuitePrelude prelude, doir.core.comptime.ComptimeHost host) {
	enum oomSource =
		"bad : () -> std.numbers.u64 = {\n"
		~ "\ts_c : std.pointer_sized = 70000000\n"
		~ "\ta_c : std.pointer_sized = 8\n"
		~ "\ts_r : std.pointer_sized = std.comptime_to_runtime(s_c)\n"
		~ "\ta_r : std.pointer_sized = std.comptime_to_runtime(a_c)\n"
		~ "\tm : std.byte_pointer = std.os.heap.allocate(s_r, a_r)\n"
		~ "\tv : std.numbers.u64 = std.reinterpret_bits(m)\n"
		~ "\t_ : _ = std.return(v)\n"
		~ "}\n"
		~ "r : std.numbers.u64 = bad()\n";
	enum timeoutSource =
		"spin : () -> std.numbers.u64 = {\n"
		~ "\tc : block = {\n\t\tt : std.u1 = 1\n\t\ttr : std.u1 = std.comptime_to_runtime(t)\n\t\t_ : _ = std.block_result(tr)\n\t}\n"
		~ "\tb : block = { _ : _ = std.block_result(std.nothing) ; }\n"
		~ "\t_ : void = std.while(c, b)\n"
		~ "\tz_c : std.numbers.u64 = 0\n"
		~ "\tz : std.numbers.u64 = std.comptime_to_runtime(z_c)\n"
		~ "\t_ : _ = std.return(z)\n"
		~ "}\n"
		~ "r : std.numbers.u64 = spin()\n";
	enum divZeroSource =
		"bad : () -> std.numbers.u64 = {\n"
		~ "\ta_c : std.numbers.u64 = 10\n"
		~ "\tb_c : std.numbers.u64 = 0\n"
		~ "\ta : std.numbers.u64 = std.comptime_to_runtime(a_c)\n"
		~ "\tb : std.numbers.u64 = std.comptime_to_runtime(b_c)\n"
		~ "\tq : std.numbers.u64 = std.integer.divide(a, b)\n"
		~ "\t_ : _ = std.return(q)\n"
		~ "}\n"
		~ "r : std.numbers.u64 = bad()\n";
	enum shiftSource =
		"bad : () -> std.numbers.u64 = {\n"
		~ "\ta_c : std.numbers.u64 = 1\n"
		~ "\tb_c : std.numbers.u64 = 64\n"
		~ "\ta : std.numbers.u64 = std.comptime_to_runtime(a_c)\n"
		~ "\tb : std.numbers.u64 = std.comptime_to_runtime(b_c)\n"
		~ "\ts : std.numbers.u64 = std.shift_left(a, b)\n"
		~ "\t_ : _ = std.return(s)\n"
		~ "}\n"
		~ "r : std.numbers.u64 = bad()\n";
	enum exitSource =
		"bad : () -> std.numbers.u64 = {\n"
		~ "\ts_c : std.u8 = 7\n"
		~ "\ts_r : std.u8 = std.comptime_to_runtime(s_c)\n"
		~ "\t_ : void = std.os.process.exit(s_r)\n"
		~ "\tz_c : std.numbers.u64 = 0\n"
		~ "\tz : std.numbers.u64 = std.comptime_to_runtime(z_c)\n"
		~ "\t_ : _ = std.return(z)\n"
		~ "}\n"
		~ "r : std.numbers.u64 = bad()\n";
	return expectTrap(prelude, host, "oom", oomSource, "IL-Memory")
		&& expectTrap(prelude, host, "timeout", timeoutSource, "IL-Steps", 0.05)
		&& expectTrap(prelude, host, "div0", divZeroSource, "UB:")
		&& expectTrap(prelude, host, "shift-ub", shiftSource, "UB:")
		&& expectTrap(prelude, host, "os-exit", exitSource, "OS-Comptime");
}


// --- suite 4: live std.os execution ------------------------------------------

private bool checkLiveOsHost(ref const SuitePrelude prelude, doir.core.comptime.ComptimeHost host) {
	immutable dirName = host == doir.core.comptime.ComptimeHost.jit ? "doir_std_suite_jit_tmp" : "doir_std_suite_mizu_tmp";
	immutable fileA = host == doir.core.comptime.ComptimeHost.jit ? "doir_std_suite_jit_tmp/alpha.txt" : "doir_std_suite_mizu_tmp/alpha.txt";
	immutable fileB = host == doir.core.comptime.ComptimeHost.jit ? "doir_std_suite_jit_tmp/beta.txt" : "doir_std_suite_mizu_tmp/beta.txt";
	scope(exit) {
		cast(void) fp.io.file.removeFile(fileA);
		cast(void) fp.io.file.removeFile(fileB);
		cast(void) fp.io.directory.removeDirectory(dirName);
	}
	fp.string.String source;
	scope(exit) fp.string.free(source);
	immutable okBuild = fp.string.concatenate(source, "dir_lit : std.c_string = \"")
		&& fp.string.concatenate(source, dirName)
		&& fp.string.concatenate(source, "\"\nfile_a_lit : std.c_string = \"")
		&& fp.string.concatenate(source, fileA)
		&& fp.string.concatenate(source, "\"\nfile_b_lit : std.c_string = \"")
		&& fp.string.concatenate(source, fileB)
		&& fp.string.concatenate(source, "\"\n")
		&& fp.string.concatenate(source, liveOsProgramBody);
	if (!okBuild) return false;
	SuiteWorld world;
	scope(exit) freeWorld(world);
	const label = hostLabel(host);
	if (!initAndEvaluate(world, prelude, fp.string.slice(source), host) || world.errorCount != 0) {
		dumpDiagnostics(world, label);
		return false;
	}
	return expectBinding(world, label, "os_ok", 1);
}

private enum liveOsProgramBody =
	"dir_ro : std.c_string = std.static.allocate_read_only(dir_lit)\n"
	~ "file_a_ro : std.c_string = std.static.allocate_read_only(file_a_lit)\n"
	~ "file_b_ro : std.c_string = std.static.allocate_read_only(file_b_lit)\n"
	~ "payload_lit : std.byte_pointer = \"DOIR-OS\"\n"
	~ "payload_ro : std.byte_pointer = std.static.allocate_read_only(payload_lit)\n"
	~ "run_os : () -> std.numbers.u64 = {\n"
	~ "\tps : std.pointer_sized = std.os.memory.page_size()\n"
	~ "\tzero_p_c : std.pointer_sized = 0\n"
	~ "\tzero_p : std.pointer_sized = std.comptime_to_runtime(zero_p_c)\n"
	~ "\tps_ok : std.u1 = std.integer.is_greater(ps, zero_p)\n"
	~ "\trw_c : std.pointer_sized = 3\n"
	~ "\tr_c : std.pointer_sized = 1\n"
	~ "\trw : std.pointer_sized = std.comptime_to_runtime(rw_c)\n"
	~ "\tr_prot : std.pointer_sized = std.comptime_to_runtime(r_c)\n"
	~ "\tpage : std.byte_pointer = std.os.memory.map(ps, rw)\n"
	~ "\tprot_rc : std.os.result = std.os.memory.protect(page, ps, r_prot)\n"
	~ "\tunmap_rc : std.os.result = std.os.memory.unmap(page, ps)\n"
	~ "\tt1 : std.os.time.instant_pointer = std.stack.allocate(std.os.time.instant)\n"
	~ "\tt2 : std.os.time.instant_pointer = std.stack.allocate(std.os.time.instant)\n"
	~ "\tw : std.os.time.instant_pointer = std.stack.allocate(std.os.time.instant)\n"
	~ "\tm1_rc : std.os.result = std.os.time.monotonic(t1)\n"
	~ "\tsleep_ns_c : std.pointer_sized = 1000000\n"
	~ "\tsleep_ns : std.pointer_sized = std.comptime_to_runtime(sleep_ns_c)\n"
	~ "\tsleep_rc : std.os.result = std.os.time.sleep(zero_p, sleep_ns)\n"
	~ "\tm2_rc : std.os.result = std.os.time.monotonic(t2)\n"
	~ "\tw_rc : std.os.result = std.os.time.wall_clock(w)\n"
	~ "\tdir_p : std.c_string = std.comptime_to_runtime(dir_ro)\n"
	~ "\tfa_p : std.c_string = std.comptime_to_runtime(file_a_ro)\n"
	~ "\tfb_p : std.c_string = std.comptime_to_runtime(file_b_ro)\n"
	~ "\tmode_dir_c : std.pointer_sized = 493\n"
	~ "\tmode_file_c : std.pointer_sized = 420\n"
	~ "\tmode_dir : std.pointer_sized = std.comptime_to_runtime(mode_dir_c)\n"
	~ "\tmode_file : std.pointer_sized = std.comptime_to_runtime(mode_file_c)\n"
	~ "\tmkdir_rc : std.os.result = std.os.directories.create(dir_p, mode_dir)\n"
	~ "\tflags_c : std.pointer_sized = 15\n"
	~ "\tflags_r : std.pointer_sized = std.comptime_to_runtime(flags_c)\n"
	~ "\tfh : std.os.result = std.os.files.open(fa_p, flags_r, mode_file)\n"
	~ "\tpay_p : std.byte_pointer = std.comptime_to_runtime(payload_ro)\n"
	~ "\tseven_c : std.pointer_sized = 7\n"
	~ "\tseven : std.pointer_sized = std.comptime_to_runtime(seven_c)\n"
	~ "\twr_rc : std.os.result = std.os.files.write(fh, pay_p, seven)\n"
	~ "\tzero_d_c : std.pointer_difference = 0\n"
	~ "\tzero_d : std.pointer_difference = std.comptime_to_runtime(zero_d_c)\n"
	~ "\tsk_rc : std.os.result = std.os.files.seek(fh, zero_d, zero_p)\n"
	~ "\tcap_c : std.pointer_sized = 64\n"
	~ "\tcap : std.pointer_sized = std.comptime_to_runtime(cap_c)\n"
	~ "\talign_c : std.pointer_sized = 8\n"
	~ "\talign_r : std.pointer_sized = std.comptime_to_runtime(align_c)\n"
	~ "\tread_buf : std.byte_pointer = std.os.heap.allocate(cap, align_r)\n"
	~ "\trd_rc : std.os.result = std.os.files.read(fh, read_buf, seven)\n"
	~ "\tfb0 : std.u8 = std.pointers.load(read_buf)\n"
	~ "\tclose_rc : std.os.result = std.os.files.close(fh)\n"
	~ "\tren_rc : std.os.result = std.os.files.rename(fa_p, fb_p)\n"
	~ "\tdh : std.os.result = std.os.directories.open(dir_p)\n"
	~ "\tnext_rc : std.os.result = std.os.directories.next(dh, read_buf, cap)\n"
	~ "\tdclose_rc : std.os.result = std.os.directories.close(dh)\n"
	~ "\tcwd_rc : std.os.result = std.os.directories.current(read_buf, cap)\n"
	~ "\t_ : void = std.os.heap.free(read_buf)\n"
	~ "\trmf_rc : std.os.result = std.os.files.remove(fb_p)\n"
	~ "\trmd_rc : std.os.result = std.os.directories.remove(dir_p)\n"
	~ "\tlock : std.byte_pointer = std.os.threads.create_lock()\n"
	~ "\t_ : void = std.os.threads.acquire(lock)\n"
	~ "\t_ : void = std.os.threads.release(lock)\n"
	~ "\tcond : std.byte_pointer = std.os.threads.create_condition()\n"
	~ "\t_ : void = std.os.threads.wake_one(cond)\n"
	~ "\t_ : void = std.os.threads.wake_all(cond)\n"
	~ "\t_ : void = std.os.threads.free_condition(cond)\n"
	~ "\t_ : void = std.os.threads.free_lock(lock)\n"
	~ "\tyield_rc : std.os.result = std.os.threads.yield()\n"
	~ "\td_byte_c : std.u8 = 68\n"
	~ "\td_byte : std.u8 = std.comptime_to_runtime(d_byte_c)\n"
	~ "\tseven_d_c : std.pointer_difference = 7\n"
	~ "\tseven_d : std.pointer_difference = std.comptime_to_runtime(seven_d_c)\n"
	~ "\tc1 : std.u1 = std.integer.is_equal(prot_rc, zero_d)\n"
	~ "\tc2 : std.u1 = std.integer.is_equal(unmap_rc, zero_d)\n"
	~ "\tc3 : std.u1 = std.integer.is_equal(m1_rc, zero_d)\n"
	~ "\tc4 : std.u1 = std.integer.is_equal(sleep_rc, zero_d)\n"
	~ "\tc5 : std.u1 = std.integer.is_equal(m2_rc, zero_d)\n"
	~ "\tc6 : std.u1 = std.integer.is_equal(w_rc, zero_d)\n"
	~ "\tc7 : std.u1 = std.integer.is_equal(mkdir_rc, zero_d)\n"
	~ "\tc8 : std.u1 = std.integer.is_equal(wr_rc, seven_d)\n"
	~ "\tc9 : std.u1 = std.integer.is_equal(sk_rc, zero_d)\n"
	~ "\tc10 : std.u1 = std.integer.is_equal(rd_rc, seven_d)\n"
	~ "\tc11 : std.u1 = std.integer.is_equal(fb0, d_byte)\n"
	~ "\tc12 : std.u1 = std.integer.is_equal(close_rc, zero_d)\n"
	~ "\tc13 : std.u1 = std.integer.is_equal(ren_rc, zero_d)\n"
	~ "\tc14 : std.u1 = std.integer.is_greater(next_rc, zero_d)\n"
	~ "\tc15 : std.u1 = std.integer.is_equal(dclose_rc, zero_d)\n"
	~ "\tc16 : std.u1 = std.integer.is_greater(cwd_rc, zero_d)\n"
	~ "\tc17 : std.u1 = std.integer.is_equal(rmf_rc, zero_d)\n"
	~ "\tc18 : std.u1 = std.integer.is_equal(rmd_rc, zero_d)\n"
	~ "\tc19 : std.u1 = std.integer.is_equal(yield_rc, zero_d)\n"
	~ "\ta1 : std.u1 = std.logical_and(ps_ok, c1)\n"
	~ "\ta2 : std.u1 = std.logical_and(a1, c2)\n"
	~ "\ta3 : std.u1 = std.logical_and(a2, c3)\n"
	~ "\ta4 : std.u1 = std.logical_and(a3, c4)\n"
	~ "\ta5 : std.u1 = std.logical_and(a4, c5)\n"
	~ "\ta6 : std.u1 = std.logical_and(a5, c6)\n"
	~ "\ta7 : std.u1 = std.logical_and(a6, c7)\n"
	~ "\ta8 : std.u1 = std.logical_and(a7, c8)\n"
	~ "\ta9 : std.u1 = std.logical_and(a8, c9)\n"
	~ "\ta10 : std.u1 = std.logical_and(a9, c10)\n"
	~ "\ta11 : std.u1 = std.logical_and(a10, c11)\n"
	~ "\ta12 : std.u1 = std.logical_and(a11, c12)\n"
	~ "\ta13 : std.u1 = std.logical_and(a12, c13)\n"
	~ "\ta14 : std.u1 = std.logical_and(a13, c14)\n"
	~ "\ta15 : std.u1 = std.logical_and(a14, c15)\n"
	~ "\ta16 : std.u1 = std.logical_and(a15, c16)\n"
	~ "\ta17 : std.u1 = std.logical_and(a16, c17)\n"
	~ "\ta18 : std.u1 = std.logical_and(a17, c18)\n"
	~ "\ta19 : std.u1 = std.logical_and(a18, c19)\n"
	~ "\tout : std.numbers.u64 = std.numbers.widen(a19)\n"
	~ "\t_ : _ = std.return(out)\n"
	~ "}\n"
	~ "os_ok : std.numbers.u64 = run_os()\n";


// --- mode 2: native x64 vs mizu float parity runner --------------------------

private enum floatParitySource =
	"f32_add : (a: std.numbers.u32, b: std.numbers.u32) -> std.numbers.u32 = { fa : std.numbers.f32 = std.reinterpret_bits(a) ; fb : std.numbers.f32 = std.reinterpret_bits(b) ; r : std.numbers.f32 = std.float.add(fa, fb) ; out : std.numbers.u32 = std.reinterpret_bits(r) ; _ : _ = std.return(out) ; }\n"
	~ "f32_sub : (a: std.numbers.u32, b: std.numbers.u32) -> std.numbers.u32 = { fa : std.numbers.f32 = std.reinterpret_bits(a) ; fb : std.numbers.f32 = std.reinterpret_bits(b) ; r : std.numbers.f32 = std.float.subtract(fa, fb) ; out : std.numbers.u32 = std.reinterpret_bits(r) ; _ : _ = std.return(out) ; }\n"
	~ "f32_mul : (a: std.numbers.u32, b: std.numbers.u32) -> std.numbers.u32 = { fa : std.numbers.f32 = std.reinterpret_bits(a) ; fb : std.numbers.f32 = std.reinterpret_bits(b) ; r : std.numbers.f32 = std.float.multiply(fa, fb) ; out : std.numbers.u32 = std.reinterpret_bits(r) ; _ : _ = std.return(out) ; }\n"
	~ "f32_div : (a: std.numbers.u32, b: std.numbers.u32) -> std.numbers.u32 = { fa : std.numbers.f32 = std.reinterpret_bits(a) ; fb : std.numbers.f32 = std.reinterpret_bits(b) ; r : std.numbers.f32 = std.float.divide(fa, fb) ; out : std.numbers.u32 = std.reinterpret_bits(r) ; _ : _ = std.return(out) ; }\n"
	~ "f32_rem : (a: std.numbers.u32, b: std.numbers.u32) -> std.numbers.u32 = { fa : std.numbers.f32 = std.reinterpret_bits(a) ; fb : std.numbers.f32 = std.reinterpret_bits(b) ; r : std.numbers.f32 = std.float.remainder(fa, fb) ; out : std.numbers.u32 = std.reinterpret_bits(r) ; _ : _ = std.return(out) ; }\n"
	~ "f32_sqrt : (a: std.numbers.u32, b: std.numbers.u32) -> std.numbers.u32 = { fa : std.numbers.f32 = std.reinterpret_bits(a) ; r : std.numbers.f32 = std.square_root(fa) ; out : std.numbers.u32 = std.reinterpret_bits(r) ; _ : _ = std.return(out) ; }\n"
	~ "f32_eq : (a: std.numbers.u32, b: std.numbers.u32) -> std.u1 = { fa : std.numbers.f32 = std.reinterpret_bits(a) ; fb : std.numbers.f32 = std.reinterpret_bits(b) ; r : std.u1 = std.float.is_equal(fa, fb) ; _ : _ = std.return(r) ; }\n"
	~ "f32_lt : (a: std.numbers.u32, b: std.numbers.u32) -> std.u1 = { fa : std.numbers.f32 = std.reinterpret_bits(a) ; fb : std.numbers.f32 = std.reinterpret_bits(b) ; r : std.u1 = std.float.is_less(fa, fb) ; _ : _ = std.return(r) ; }\n"
	~ "f64_add : (a: std.numbers.u64, b: std.numbers.u64) -> std.numbers.u64 = { fa : std.numbers.f64 = std.reinterpret_bits(a) ; fb : std.numbers.f64 = std.reinterpret_bits(b) ; r : std.numbers.f64 = std.float.add(fa, fb) ; out : std.numbers.u64 = std.reinterpret_bits(r) ; _ : _ = std.return(out) ; }\n"
	~ "f64_sub : (a: std.numbers.u64, b: std.numbers.u64) -> std.numbers.u64 = { fa : std.numbers.f64 = std.reinterpret_bits(a) ; fb : std.numbers.f64 = std.reinterpret_bits(b) ; r : std.numbers.f64 = std.float.subtract(fa, fb) ; out : std.numbers.u64 = std.reinterpret_bits(r) ; _ : _ = std.return(out) ; }\n"
	~ "f64_mul : (a: std.numbers.u64, b: std.numbers.u64) -> std.numbers.u64 = { fa : std.numbers.f64 = std.reinterpret_bits(a) ; fb : std.numbers.f64 = std.reinterpret_bits(b) ; r : std.numbers.f64 = std.float.multiply(fa, fb) ; out : std.numbers.u64 = std.reinterpret_bits(r) ; _ : _ = std.return(out) ; }\n"
	~ "f64_div : (a: std.numbers.u64, b: std.numbers.u64) -> std.numbers.u64 = { fa : std.numbers.f64 = std.reinterpret_bits(a) ; fb : std.numbers.f64 = std.reinterpret_bits(b) ; r : std.numbers.f64 = std.float.divide(fa, fb) ; out : std.numbers.u64 = std.reinterpret_bits(r) ; _ : _ = std.return(out) ; }\n"
	~ "f64_rem : (a: std.numbers.u64, b: std.numbers.u64) -> std.numbers.u64 = { fa : std.numbers.f64 = std.reinterpret_bits(a) ; fb : std.numbers.f64 = std.reinterpret_bits(b) ; r : std.numbers.f64 = std.float.remainder(fa, fb) ; out : std.numbers.u64 = std.reinterpret_bits(r) ; _ : _ = std.return(out) ; }\n"
	~ "f64_sqrt : (a: std.numbers.u64, b: std.numbers.u64) -> std.numbers.u64 = { fa : std.numbers.f64 = std.reinterpret_bits(a) ; r : std.numbers.f64 = std.square_root(fa) ; out : std.numbers.u64 = std.reinterpret_bits(r) ; _ : _ = std.return(out) ; }\n"
	~ "f64_eq : (a: std.numbers.u64, b: std.numbers.u64) -> std.u1 = { fa : std.numbers.f64 = std.reinterpret_bits(a) ; fb : std.numbers.f64 = std.reinterpret_bits(b) ; r : std.u1 = std.float.is_equal(fa, fb) ; _ : _ = std.return(r) ; }\n"
	~ "f64_lt : (a: std.numbers.u64, b: std.numbers.u64) -> std.u1 = { fa : std.numbers.f64 = std.reinterpret_bits(a) ; fb : std.numbers.f64 = std.reinterpret_bits(b) ; r : std.u1 = std.float.is_less(fa, fb) ; _ : _ = std.return(r) ; }\n"
	~ "f32_to_f64 : (a: std.numbers.u32, b: std.numbers.u32) -> std.numbers.u64 = { fa : std.numbers.f32 = std.reinterpret_bits(a) ; r : std.numbers.f64 = std.numbers.float_convert(fa) ; out : std.numbers.u64 = std.reinterpret_bits(r) ; _ : _ = std.return(out) ; }\n"
	~ "f64_to_f32 : (a: std.numbers.u64, b: std.numbers.u64) -> std.numbers.u32 = { fa : std.numbers.f64 = std.reinterpret_bits(a) ; r : std.numbers.f32 = std.numbers.float_convert(fa) ; out : std.numbers.u32 = std.reinterpret_bits(r) ; _ : _ = std.return(out) ; }\n"
	~ "i8_to_f32 : (a: std.numbers.i8, b: std.numbers.u64) -> std.numbers.u32 = { r : std.numbers.f32 = std.numbers.float_convert(a) ; out : std.numbers.u32 = std.reinterpret_bits(r) ; _ : _ = std.return(out) ; }\n"
	~ "u8_to_f32 : (a: std.u8, b: std.numbers.u64) -> std.numbers.u32 = { r : std.numbers.f32 = std.numbers.float_convert(a) ; out : std.numbers.u32 = std.reinterpret_bits(r) ; _ : _ = std.return(out) ; }\n"
	~ "i16_to_f32 : (a: std.numbers.i16, b: std.numbers.u64) -> std.numbers.u32 = { r : std.numbers.f32 = std.numbers.float_convert(a) ; out : std.numbers.u32 = std.reinterpret_bits(r) ; _ : _ = std.return(out) ; }\n"
	~ "u16_to_f32 : (a: std.numbers.u16, b: std.numbers.u64) -> std.numbers.u32 = { r : std.numbers.f32 = std.numbers.float_convert(a) ; out : std.numbers.u32 = std.reinterpret_bits(r) ; _ : _ = std.return(out) ; }\n"
	~ "i32_to_f32 : (a: std.numbers.i32, b: std.numbers.u64) -> std.numbers.u32 = { r : std.numbers.f32 = std.numbers.float_convert(a) ; out : std.numbers.u32 = std.reinterpret_bits(r) ; _ : _ = std.return(out) ; }\n"
	~ "u32_to_f32 : (a: std.numbers.u32, b: std.numbers.u64) -> std.numbers.u32 = { r : std.numbers.f32 = std.numbers.float_convert(a) ; out : std.numbers.u32 = std.reinterpret_bits(r) ; _ : _ = std.return(out) ; }\n"
	~ "i64_to_f32 : (a: std.numbers.i64, b: std.numbers.u64) -> std.numbers.u32 = { r : std.numbers.f32 = std.numbers.float_convert(a) ; out : std.numbers.u32 = std.reinterpret_bits(r) ; _ : _ = std.return(out) ; }\n"
	~ "u64_to_f32 : (a: std.numbers.u64, b: std.numbers.u64) -> std.numbers.u32 = { r : std.numbers.f32 = std.numbers.float_convert(a) ; out : std.numbers.u32 = std.reinterpret_bits(r) ; _ : _ = std.return(out) ; }\n"
	~ "i8_to_f64 : (a: std.numbers.i8, b: std.numbers.u64) -> std.numbers.u64 = { r : std.numbers.f64 = std.numbers.float_convert(a) ; out : std.numbers.u64 = std.reinterpret_bits(r) ; _ : _ = std.return(out) ; }\n"
	~ "u8_to_f64 : (a: std.u8, b: std.numbers.u64) -> std.numbers.u64 = { r : std.numbers.f64 = std.numbers.float_convert(a) ; out : std.numbers.u64 = std.reinterpret_bits(r) ; _ : _ = std.return(out) ; }\n"
	~ "i16_to_f64 : (a: std.numbers.i16, b: std.numbers.u64) -> std.numbers.u64 = { r : std.numbers.f64 = std.numbers.float_convert(a) ; out : std.numbers.u64 = std.reinterpret_bits(r) ; _ : _ = std.return(out) ; }\n"
	~ "u16_to_f64 : (a: std.numbers.u16, b: std.numbers.u64) -> std.numbers.u64 = { r : std.numbers.f64 = std.numbers.float_convert(a) ; out : std.numbers.u64 = std.reinterpret_bits(r) ; _ : _ = std.return(out) ; }\n"
	~ "i32_to_f64 : (a: std.numbers.i32, b: std.numbers.u64) -> std.numbers.u64 = { r : std.numbers.f64 = std.numbers.float_convert(a) ; out : std.numbers.u64 = std.reinterpret_bits(r) ; _ : _ = std.return(out) ; }\n"
	~ "u32_to_f64 : (a: std.numbers.u32, b: std.numbers.u64) -> std.numbers.u64 = { r : std.numbers.f64 = std.numbers.float_convert(a) ; out : std.numbers.u64 = std.reinterpret_bits(r) ; _ : _ = std.return(out) ; }\n"
	~ "i64_to_f64 : (a: std.numbers.i64, b: std.numbers.u64) -> std.numbers.u64 = { r : std.numbers.f64 = std.numbers.float_convert(a) ; out : std.numbers.u64 = std.reinterpret_bits(r) ; _ : _ = std.return(out) ; }\n"
	~ "u64_to_f64 : (a: std.numbers.u64, b: std.numbers.u64) -> std.numbers.u64 = { r : std.numbers.f64 = std.numbers.float_convert(a) ; out : std.numbers.u64 = std.reinterpret_bits(r) ; _ : _ = std.return(out) ; }\n"
	~ "f32_to_i8 : (a: std.numbers.u32, b: std.numbers.u64) -> std.numbers.i8 = { fa : std.numbers.f32 = std.reinterpret_bits(a) ; out : std.numbers.i8 = std.numbers.float_convert(fa) ; _ : _ = std.return(out) ; }\n"
	~ "f32_to_u8 : (a: std.numbers.u32, b: std.numbers.u64) -> std.u8 = { fa : std.numbers.f32 = std.reinterpret_bits(a) ; out : std.u8 = std.numbers.float_convert(fa) ; _ : _ = std.return(out) ; }\n"
	~ "f32_to_i16 : (a: std.numbers.u32, b: std.numbers.u64) -> std.numbers.i16 = { fa : std.numbers.f32 = std.reinterpret_bits(a) ; out : std.numbers.i16 = std.numbers.float_convert(fa) ; _ : _ = std.return(out) ; }\n"
	~ "f32_to_u16 : (a: std.numbers.u32, b: std.numbers.u64) -> std.numbers.u16 = { fa : std.numbers.f32 = std.reinterpret_bits(a) ; out : std.numbers.u16 = std.numbers.float_convert(fa) ; _ : _ = std.return(out) ; }\n"
	~ "f32_to_i32 : (a: std.numbers.u32, b: std.numbers.u64) -> std.numbers.i32 = { fa : std.numbers.f32 = std.reinterpret_bits(a) ; out : std.numbers.i32 = std.numbers.float_convert(fa) ; _ : _ = std.return(out) ; }\n"
	~ "f32_to_u32 : (a: std.numbers.u32, b: std.numbers.u64) -> std.numbers.u32 = { fa : std.numbers.f32 = std.reinterpret_bits(a) ; out : std.numbers.u32 = std.numbers.float_convert(fa) ; _ : _ = std.return(out) ; }\n"
	~ "f32_to_i64 : (a: std.numbers.u32, b: std.numbers.u64) -> std.numbers.i64 = { fa : std.numbers.f32 = std.reinterpret_bits(a) ; out : std.numbers.i64 = std.numbers.float_convert(fa) ; _ : _ = std.return(out) ; }\n"
	~ "f32_to_u64 : (a: std.numbers.u32, b: std.numbers.u64) -> std.numbers.u64 = { fa : std.numbers.f32 = std.reinterpret_bits(a) ; out : std.numbers.u64 = std.numbers.float_convert(fa) ; _ : _ = std.return(out) ; }\n"
	~ "f64_to_i8 : (a: std.numbers.u64, b: std.numbers.u64) -> std.numbers.i8 = { fa : std.numbers.f64 = std.reinterpret_bits(a) ; out : std.numbers.i8 = std.numbers.float_convert(fa) ; _ : _ = std.return(out) ; }\n"
	~ "f64_to_u8 : (a: std.numbers.u64, b: std.numbers.u64) -> std.u8 = { fa : std.numbers.f64 = std.reinterpret_bits(a) ; out : std.u8 = std.numbers.float_convert(fa) ; _ : _ = std.return(out) ; }\n"
	~ "f64_to_i16 : (a: std.numbers.u64, b: std.numbers.u64) -> std.numbers.i16 = { fa : std.numbers.f64 = std.reinterpret_bits(a) ; out : std.numbers.i16 = std.numbers.float_convert(fa) ; _ : _ = std.return(out) ; }\n"
	~ "f64_to_u16 : (a: std.numbers.u64, b: std.numbers.u64) -> std.numbers.u16 = { fa : std.numbers.f64 = std.reinterpret_bits(a) ; out : std.numbers.u16 = std.numbers.float_convert(fa) ; _ : _ = std.return(out) ; }\n"
	~ "f64_to_i32 : (a: std.numbers.u64, b: std.numbers.u64) -> std.numbers.i32 = { fa : std.numbers.f64 = std.reinterpret_bits(a) ; out : std.numbers.i32 = std.numbers.float_convert(fa) ; _ : _ = std.return(out) ; }\n"
	~ "f64_to_u32 : (a: std.numbers.u64, b: std.numbers.u64) -> std.numbers.u32 = { fa : std.numbers.f64 = std.reinterpret_bits(a) ; out : std.numbers.u32 = std.numbers.float_convert(fa) ; _ : _ = std.return(out) ; }\n"
	~ "f64_to_i64 : (a: std.numbers.u64, b: std.numbers.u64) -> std.numbers.i64 = { fa : std.numbers.f64 = std.reinterpret_bits(a) ; out : std.numbers.i64 = std.numbers.float_convert(fa) ; _ : _ = std.return(out) ; }\n"
	~ "f64_to_u64 : (a: std.numbers.u64, b: std.numbers.u64) -> std.numbers.u64 = { fa : std.numbers.f64 = std.reinterpret_bits(a) ; out : std.numbers.u64 = std.numbers.float_convert(fa) ; _ : _ = std.return(out) ; }\n";

private const(char)[] nextField(const(char)[] line, ref size_t cursor) {
	while (cursor < line.length && line[cursor] == ' ') ++cursor;
	immutable start = cursor;
	while (cursor < line.length && line[cursor] != ' ') ++cursor;
	return line[start .. cursor];
}

private ulong parseHex(const(char)[] text) {
	ulong value = 0;
	foreach (character; text)
		value = (value << 4) | (character <= '9' ? character - '0' : (character | 0x20) - 'a' + 10);
	return value;
}

private bool runFloatParityLine(
	const(char)[] line,
	ref doir.core.jit.Jit x64Jit,
	ref doir.core.jit.Jit mizuJit,
	bool hasX64,
) {
	size_t cursor = 0;
	const name = nextField(line, cursor);
	ulong[2] arguments = [parseHex(nextField(line, cursor)), parseHex(nextField(line, cursor))];
	ulong mizuBits;
	mizuBits = 0;
	if (!doir.core.jit.call(mizuJit, name, arguments[], mizuBits)) return false;
	ulong x64Bits;
	x64Bits = mizuBits;
	if (hasX64 && !doir.core.jit.call(x64Jit, name, arguments[], x64Bits)) return false;
	char[fp.string.numbers.maxHexSize] x64Buffer;
	char[fp.string.numbers.maxHexSize] mizuBuffer;
	return !fp.io.print(
		fp.string.numbers.formatHex(x64Bits, x64Buffer),
		' ',
		fp.string.numbers.formatHex(mizuBits, mizuBuffer),
		'\n',
	).isNull;
}

private int runFloatParity(ref const SuitePrelude prelude, const(char)[] casesPath) {
	auto casesText = fp.io.readFile(casesPath);
	if (casesText.isNull) {
		cast(void) fp.io.print(fp.io.Console.error, "std_suite: cannot read float parity cases file\n");
		return 2;
	}
	scope(exit) fp.string.free(casesText.get);
	SuiteWorld mizuWorld;
	scope(exit) freeWorld(mizuWorld);
	if (!initAndEvaluate(mizuWorld, prelude, floatParitySource, doir.core.comptime.ComptimeHost.mizu) || mizuWorld.errorCount != 0) {
		dumpDiagnostics(mizuWorld, "float-parity-mizu");
		return 1;
	}
	auto mizuJit = doir.core.jit.create(mizuWorld.evaluation);
	scope(exit) doir.core.jit.free(mizuJit);
	if (!doir.core.jit.compileAll(mizuJit)) {
		cast(void) fp.io.print(fp.io.Console.error, "std_suite: failed to compile float parity module on mizu\n");
		return 1;
	}
	doir.core.jit.Jit unusedJit;
	const all = fp.string.slice(casesText.get);
	size_t start = 0;
	foreach (i, character; all) {
		if (character != '\n') continue;
		if (i > start && !runFloatParityLine(all[start .. i], unusedJit, mizuJit, false)) {
			cast(void) fp.io.print(fp.io.Console.error, "std_suite: float parity execution failed on line `", all[start .. i], "`\n");
			return 1;
		}
		start = i + 1;
	}
	return 0;
}


// --- suite 4: std.meta.ir store inspection and IR rewriting ------------------

private enum metaIrSource =
	"helper_a : (x: std.numbers.u64) -> std.numbers.u64 = {\n"
	~ "\t_ : _ = std.return(x)\n"
	~ "}\n"
	~ "helper_b : (a: std.numbers.u64, b: std.numbers.u64) -> std.numbers.u64 = {\n"
	~ "\tsum : std.numbers.u64 = std.integer.add(a, b)\n"
	~ "\t_ : _ = std.return(sum)\n"
	~ "}\n"
	~ "subject : (v: std.numbers.u64) -> std.numbers.u64 = {\n"
	~ "\tr : std.numbers.u64 = helper_a(v)\n"
	~ "\t_ : _ = std.return(r)\n"
	~ "}\n"
	~ "rewrite_subject : (fn_e: std.meta.entity) -> std.pointer_sized = {\n"
	~ "\thb : std.u1 = std.meta.ir.has_body(fn_e)\n"
	~ "\tib : std.u1 = std.meta.ir.is_block(fn_e)\n"
	~ "\tzero : std.pointer_sized = 0\n"
	~ "\tzero_r : std.pointer_sized = std.comptime_to_runtime(zero)\n"
	~ "\ts0 : std.meta.entity = std.meta.ir.statement(fn_e, zero_r)\n"
	~ "\tic : std.u1 = std.meta.ir.is_call(s0)\n"
	~ "\tcal : std.meta.entity = std.meta.ir.callee(s0)\n"
	~ "\tpar : std.meta.entity = std.meta.ir.parent(s0)\n"
	~ "\tha_e : std.meta.entity = std.meta.entity_of(helper_a)\n"
	~ "\thb_e : std.meta.entity = std.meta.entity_of(helper_b)\n"
	~ "\tu64_e : std.meta.entity = std.meta.entity_of(std.numbers.u64)\n"
	~ "\tten_c : std.pointer_sized = 10\n"
	~ "\tten_r : std.pointer_sized = std.comptime_to_runtime(ten_c)\n"
	~ "\tk_ent : std.meta.entity = std.meta.ir.create_constant(par, s0, u64_e, ten_r)\n"
	~ "\tisk : std.u1 = std.meta.ir.is_constant(k_ent)\n"
	~ "\tkval : std.pointer_sized = std.meta.ir.constant_integer(k_ent)\n"
	~ "\tnc : std.meta.entity = std.meta.ir.create_call(par, s0, u64_e, hb_e)\n"
	~ "\ta0 : std.meta.entity = std.meta.argument(s0, zero_r)\n"
	~ "\t_ : std.meta.entity = std.meta.ir.append_argument(nc, a0)\n"
	~ "\t_ : std.meta.entity = std.meta.ir.append_argument(nc, k_ent)\n"
	~ "\t_ : std.meta.entity = std.meta.ir.replace_callee(nc, hb_e)\n"
	~ "\tone : std.pointer_sized = 1\n"
	~ "\tone_r : std.pointer_sized = std.comptime_to_runtime(one)\n"
	~ "\t_ : std.meta.entity = std.meta.ir.replace_argument(nc, one_r, k_ent)\n"
	~ "\tuses : std.pointer_sized = std.meta.ir.replace_uses(s0, nc)\n"
	~ "\trem : std.u1 = std.meta.ir.remove_statement(par, s0)\n"
	~ "\tcnt : std.pointer_sized = std.meta.ir.statement_count(par)\n"
	~ "\tcal_ok : std.u1 = std.integer.is_equal(cal, ha_e)\n"
	~ "\tflags_ok_1 : std.u1 = std.logical_and(hb, ib)\n"
	~ "\tflags_ok_2 : std.u1 = std.logical_and(ic, isk)\n"
	~ "\tflags_ok_3 : std.u1 = std.logical_and(rem, cal_ok)\n"
	~ "\tflags_ok_a : std.u1 = std.logical_and(flags_ok_1, flags_ok_2)\n"
	~ "\tflags_ok : std.u1 = std.logical_and(flags_ok_a, flags_ok_3)\n"
	~ "\tflags_u : std.pointer_sized = std.numbers.widen(flags_ok)\n"
	~ "\thundred : std.pointer_sized = 100\n"
	~ "\thundred_r : std.pointer_sized = std.comptime_to_runtime(hundred)\n"
	~ "\tpart1 : std.pointer_sized = std.integer.multiply(flags_u, hundred_r)\n"
	~ "\tpart2 : std.pointer_sized = std.integer.add(part1, kval)\n"
	~ "\tpart3 : std.pointer_sized = std.integer.add(part2, uses)\n"
	~ "\tout : std.pointer_sized = std.integer.add(part3, cnt)\n"
	~ "\t_ : _ = std.return(out)\n"
	~ "}\n"
	~ "subj_e : std.meta.entity = std.meta.entity_of(subject)\n"
	~ "score : std.pointer_sized = rewrite_subject(subj_e)\n";

private bool checkMetaIrHost(ref const SuitePrelude prelude, doir.core.comptime.ComptimeHost host) {
	SuiteWorld world;
	scope(exit) freeWorld(world);
	const label = hostLabel(host);
	if (!initAndEvaluate(world, prelude, metaIrSource, host) || world.errorCount != 0) {
		dumpDiagnostics(world, label);
		return false;
	}
	if (!expectBinding(world, label, "score", 114)) return false;
	if (world.evaluation.storeMutations < 6) {
		cast(void) fp.io.print(fp.io.Console.error, "std_suite FAIL [meta.ir/", label, "]: storeMutations was ", world.evaluation.storeMutations, ", expected >= 6\n");
		return false;
	}
	return true;
}


// --- entry point -------------------------------------------------------------

private bool runSuiteOnHost(ref const SuitePrelude prelude, doir.core.comptime.ComptimeHost host) {
	return checkReflectionHost(prelude, host)
		&& checkAttributesAndDiagnosticsHost(prelude, host)
		&& checkComptimeTrapsHost(prelude, host)
		&& checkLiveOsHost(prelude, host)
		&& checkMetaIrHost(prelude, host);
}

extern(C) int main(int argc, char** argv) {
	const(char)[] preludeDir = null;
	const(char)[] floatParityPath = null;
	for (int i = 1; i < argc; ++i) {
		const argument = fp.string.slice(argv[i]);
		if (argument == "--prelude" && i + 1 < argc) preludeDir = fp.string.slice(argv[++i]);
		else if (argument == "--float-parity" && i + 1 < argc) floatParityPath = fp.string.slice(argv[++i]);
	}
	SuitePrelude prelude = SuitePrelude(
		preludeFile(fp.string.slice(argv[0]), preludeDir, "reference/compiler.doir"),
		preludeFile(fp.string.slice(argv[0]), preludeDir, "std/standard.doir"),
	);
	scope(exit) {
		fp.string.free(prelude.compilerPath);
		fp.string.free(prelude.standardPath);
	}
	if (prelude.compilerPath.isNull || prelude.standardPath.isNull) return 2;
	if (floatParityPath !is null) return runFloatParity(prelude, floatParityPath);

	if (!runSuiteOnHost(prelude, doir.core.comptime.ComptimeHost.mizu)) return 1;
	cast(void) fp.io.print("std_suite: reflection, numeric queries, attributes, diagnostics, checked comptime memory/traps, and live std.os passed on baked-in mizu\n");
	return 0;
}
