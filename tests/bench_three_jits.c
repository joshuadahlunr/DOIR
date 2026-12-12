/*
 * Release head-to-head C99 performance benchmark comparing all three DOIR JIT tiers:
 *   1. Mizu JIT (`doir_mizu_jit_create`)
 *   2. Core JIT (`doir_core_jit_create`)
 *   3. Full JIT (`doir_full_jit_create`)
 *
 * All three tiers run inside one process/binary with identical DOIR sources,
 * identical `clock_gettime(CLOCK_MONOTONIC)` timing, and strict answer verification.
 *
 * Modes:
 *   bench_three_jits --mode=cold  --tier=mizu|core|full --prelude-dir=.
 *   bench_three_jits --mode=suite --tier=mizu|core|full --prelude-dir=. --module-root=<dir>
 */
#define _POSIX_C_SOURCE 200809L

#include "doir.h"

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define CHECK(cond, label)                                                     \
	do {                                                                   \
		if (!(cond)) {                                                 \
			fprintf(stderr, "bench_three_jits FAIL (%s:%d): %s\n", \
				__FILE__, __LINE__, (label));                  \
			exit(1);                                               \
		}                                                              \
	} while (0)

typedef uint64_t (*u64_u64_fn)(uint64_t);

static u64_u64_fn ptr_to_u64_1(void* ptr) {
	u64_u64_fn out = NULL;
	memcpy(&out, &ptr, sizeof(out));
	return out;
}

static uint64_t now_ns(void) {
	struct timespec ts;
	clock_gettime(CLOCK_MONOTONIC, &ts);
	return (uint64_t) ts.tv_sec * 1000000000ull + (uint64_t) ts.tv_nsec;
}

static int cmp_double(const void* a, const void* b) {
	double x = *(const double*) a;
	double y = *(const double*) b;
	return (x > y) - (x < y);
}

static double median_of(double* values, size_t count) {
	qsort(values, count, sizeof(double), cmp_double);
	return values[count / 2u];
}

static doir_context_t* create_tier(
	const char* tier,
	const char* prelude_dir,
	const char* module_root,
	const uint8_t* std_bin,
	size_t std_bin_len,
	const uint8_t* backend_bin,
	size_t backend_bin_len
) {
	doir_context_t* ctx = NULL;
	if (strcmp(tier, "full") == 0) {
		doir_full_options_t fopts;
		doir_full_options_init(&fopts);
		fopts.core.prelude_dir = prelude_dir;
		fopts.core.backend_bin_bytes = backend_bin;
		fopts.core.backend_bin_len = backend_bin_len;
		fopts.core.disable_lowering_provenance = true;
		fopts.module_root = module_root;
		fopts.comptime_host = DOIR_COMPTIME_JIT;
		CHECK(doir_full_jit_create(&fopts, &ctx) == DOIR_OK && ctx != NULL, "create Full JIT");
		return ctx;
	}
	doir_options_t opts;
	doir_options_init(&opts);
	opts.prelude_dir = prelude_dir;
	opts.std_bin_bytes = std_bin;
	opts.std_bin_len = std_bin_len;
	opts.backend_bin_bytes = backend_bin;
	opts.backend_bin_len = backend_bin_len;
	opts.disable_lowering_provenance = true;
	if (strcmp(tier, "core") == 0) {
		CHECK(doir_core_jit_create(&opts, &ctx) == DOIR_OK && ctx != NULL, "create Core JIT");
	} else {
		CHECK(doir_mizu_jit_create(&opts, &ctx) == DOIR_OK && ctx != NULL, "create Mizu JIT");
	}
	return ctx;
}

static const char HOT_WORKLOAD_A[] =
	"u64_ptr : type = compiler.pointer(std.numbers.u64)\n"
	"add1 : (x: std.numbers.u64) -> std.numbers.u64 = {\n"
	"\tone_c : std.numbers.u64 = 1\n"
	"\tone : std.numbers.u64 = std.comptime_to_runtime(one_c)\n"
	"\tr : std.numbers.u64 = std.integer.add(x, one)\n"
	"\t_ : _ = std.return(r)\n"
	"}\n"
	"fib : (n: std.numbers.u64) -> std.numbers.u64 = {\n"
	"\tone_c : std.numbers.u64 = 1\n"
	"\ttwo_c : std.numbers.u64 = 2\n"
	"\tone : std.numbers.u64 = std.comptime_to_runtime(one_c)\n"
	"\ttwo : std.numbers.u64 = std.comptime_to_runtime(two_c)\n"
	"\tbase : std.u1 = std.integer.is_less_equal(n, one)\n"
	"\tbase_b : block = {\n"
	"\t\t_ : _ = std.block_result(n)\n"
	"\t}\n"
	"\trec_b : block = {\n"
	"\t\tn1 : std.numbers.u64 = std.integer.subtract(n, one)\n"
	"\t\tn2 : std.numbers.u64 = std.integer.subtract(n, two)\n"
	"\t\tf1 : std.numbers.u64 = fib(n1)\n"
	"\t\tf2 : std.numbers.u64 = fib(n2)\n"
	"\t\tsum : std.numbers.u64 = std.integer.add(f1, f2)\n"
	"\t\t_ : _ = std.block_result(sum)\n"
	"\t}\n"
	"\tout : std.numbers.u64 = std.if(base, base_b, rec_b)\n"
	"\t_ : _ = std.return(out)\n"
	"}\n"
	"sum_to : (n: std.numbers.u64) -> std.numbers.u64 = {\n"
	"\tzero_c : std.numbers.u64 = 0\n"
	"\tone_c : std.numbers.u64 = 1\n"
	"\tzero : std.numbers.u64 = std.comptime_to_runtime(zero_c)\n"
	"\tone : std.numbers.u64 = std.comptime_to_runtime(one_c)\n"
	"\ti_cell : u64_ptr = std.stack.allocate(std.numbers.u64)\n"
	"\tacc_cell : u64_ptr = std.stack.allocate(std.numbers.u64)\n"
	"\t_ : std.numbers.u64 = std.pointers.store(i_cell, zero)\n"
	"\t_ : std.numbers.u64 = std.pointers.store(acc_cell, zero)\n"
	"\tcond : block = {\n"
	"\t\tcur : std.numbers.u64 = std.pointers.load(i_cell)\n"
	"\t\tkeep : std.u1 = std.integer.is_less(cur, n)\n"
	"\t\t_ : _ = std.block_result(keep)\n"
	"\t}\n"
	"\tbody : block = {\n"
	"\t\tcur : std.numbers.u64 = std.pointers.load(i_cell)\n"
	"\t\tacc : std.numbers.u64 = std.pointers.load(acc_cell)\n"
	"\t\tnext_acc : std.numbers.u64 = std.integer.add(acc, cur)\n"
	"\t\tnext_i : std.numbers.u64 = std.integer.add(cur, one)\n"
	"\t\t_ : std.numbers.u64 = std.pointers.store(acc_cell, next_acc)\n"
	"\t\t_ : std.numbers.u64 = std.pointers.store(i_cell, next_i)\n"
	"\t\t_ : _ = std.block_result(std.nothing)\n"
	"\t}\n"
	"\t_ : void = std.while(cond, body)\n"
	"\tfinal_acc : std.numbers.u64 = std.pointers.load(acc_cell)\n"
	"\t_ : _ = std.return(final_acc)\n"
	"}\n";

static const char HOT_WORKLOAD_B[] =
	"collatz_steps : (start: std.numbers.u64) -> std.numbers.u64 = {\n"
	"\tzero_c : std.numbers.u64 = 0\n"
	"\tone_c : std.numbers.u64 = 1\n"
	"\ttwo_c : std.numbers.u64 = 2\n"
	"\tthree_c : std.numbers.u64 = 3\n"
	"\tzero : std.numbers.u64 = std.comptime_to_runtime(zero_c)\n"
	"\tone : std.numbers.u64 = std.comptime_to_runtime(one_c)\n"
	"\ttwo : std.numbers.u64 = std.comptime_to_runtime(two_c)\n"
	"\tthree : std.numbers.u64 = std.comptime_to_runtime(three_c)\n"
	"\tv_cell : u64_ptr = std.stack.allocate(std.numbers.u64)\n"
	"\ts_cell : u64_ptr = std.stack.allocate(std.numbers.u64)\n"
	"\t_ : std.numbers.u64 = std.pointers.store(v_cell, start)\n"
	"\t_ : std.numbers.u64 = std.pointers.store(s_cell, zero)\n"
	"\tcond : block = {\n"
	"\t\tv : std.numbers.u64 = std.pointers.load(v_cell)\n"
	"\t\tkeep : std.u1 = std.integer.is_not_equal(v, one)\n"
	"\t\t_ : _ = std.block_result(keep)\n"
	"\t}\n"
	"\tbody : block = {\n"
	"\t\tv : std.numbers.u64 = std.pointers.load(v_cell)\n"
	"\t\todd : std.numbers.u64 = std.integer.remainder(v, two)\n"
	"\t\tis_even : std.u1 = std.integer.is_equal(odd, zero)\n"
	"\t\teven_b : block = {\n"
	"\t\t\thalf : std.numbers.u64 = std.integer.divide(v, two)\n"
	"\t\t\t_ : _ = std.block_result(half)\n"
	"\t\t}\n"
	"\t\todd_b : block = {\n"
	"\t\t\ttr : std.numbers.u64 = std.integer.multiply(v, three)\n"
	"\t\t\tnx : std.numbers.u64 = std.integer.add(tr, one)\n"
	"\t\t\t_ : _ = std.block_result(nx)\n"
	"\t\t}\n"
	"\t\tnext_v : std.numbers.u64 = std.if(is_even, even_b, odd_b)\n"
	"\t\tst : std.numbers.u64 = std.pointers.load(s_cell)\n"
	"\t\tnext_s : std.numbers.u64 = std.integer.add(st, one)\n"
	"\t\t_ : std.numbers.u64 = std.pointers.store(v_cell, next_v)\n"
	"\t\t_ : std.numbers.u64 = std.pointers.store(s_cell, next_s)\n"
	"\t\t_ : _ = std.block_result(std.nothing)\n"
	"\t}\n"
	"\t_ : void = std.while(cond, body)\n"
	"\tout : std.numbers.u64 = std.pointers.load(s_cell)\n"
	"\t_ : _ = std.return(out)\n"
	"}\n"
	"collatz_sum : (limit: std.numbers.u64) -> std.numbers.u64 = {\n"
	"\tzero_c : std.numbers.u64 = 0\n"
	"\tone_c : std.numbers.u64 = 1\n"
	"\tzero : std.numbers.u64 = std.comptime_to_runtime(zero_c)\n"
	"\tone : std.numbers.u64 = std.comptime_to_runtime(one_c)\n"
	"\ti_cell : u64_ptr = std.stack.allocate(std.numbers.u64)\n"
	"\tsum_cell : u64_ptr = std.stack.allocate(std.numbers.u64)\n"
	"\t_ : std.numbers.u64 = std.pointers.store(i_cell, one)\n"
	"\t_ : std.numbers.u64 = std.pointers.store(sum_cell, zero)\n"
	"\tcond : block = {\n"
	"\t\tcur : std.numbers.u64 = std.pointers.load(i_cell)\n"
	"\t\tkeep : std.u1 = std.integer.is_less_equal(cur, limit)\n"
	"\t\t_ : _ = std.block_result(keep)\n"
	"\t}\n"
	"\tbody : block = {\n"
	"\t\tcur : std.numbers.u64 = std.pointers.load(i_cell)\n"
	"\t\tsteps : std.numbers.u64 = collatz_steps(cur)\n"
	"\t\ttot : std.numbers.u64 = std.pointers.load(sum_cell)\n"
	"\t\tnext_tot : std.numbers.u64 = std.integer.add(tot, steps)\n"
	"\t\tnext_i : std.numbers.u64 = std.integer.add(cur, one)\n"
	"\t\t_ : std.numbers.u64 = std.pointers.store(sum_cell, next_tot)\n"
	"\t\t_ : std.numbers.u64 = std.pointers.store(i_cell, next_i)\n"
	"\t\t_ : _ = std.block_result(std.nothing)\n"
	"\t}\n"
	"\t_ : void = std.while(cond, body)\n"
	"\tout : std.numbers.u64 = std.pointers.load(sum_cell)\n"
	"\t_ : _ = std.return(out)\n"
	"}\n";

static char* generate_64fn_source(size_t* out_len, size_t* out_edit_offset, uint64_t fn32_k) {
	size_t cap = 65536u;
	char* buf = (char*) malloc(cap);
	CHECK(buf != NULL, "alloc 64fn source");
	size_t pos = 0u;
	*out_edit_offset = 0u;
	for (size_t i = 0; i < 64u; ++i) {
		uint64_t k = (i == 32u) ? fn32_k : (100u + (uint64_t) i);
		int wrote = snprintf(
			buf + pos,
			cap - pos,
			"fn_%zu : (x: std.numbers.u64) -> std.numbers.u64 = {\n"
			"\tk_c : std.numbers.u64 = %llu\n",
			i,
			(unsigned long long) k
		);
		CHECK(wrote > 0 && pos + (size_t) wrote < cap, "format fn header");
		if (i == 32u) {
			/* Offset of the 3-digit literal `%llu` on the `k_c` line. */
			*out_edit_offset = pos + (size_t) wrote - 4u;
		}
		pos += (size_t) wrote;
		wrote = snprintf(
			buf + pos,
			cap - pos,
			"\tk : std.numbers.u64 = std.comptime_to_runtime(k_c)\n"
			"\tflag : std.u1 = std.integer.is_less(x, k)\n"
			"\tlo_b : block = {\n"
			"\t\ts : std.numbers.u64 = std.integer.add(x, k)\n"
			"\t\t_ : _ = std.block_result(s)\n"
			"\t}\n"
			"\thi_b : block = {\n"
			"\t\td : std.numbers.u64 = std.integer.subtract(x, k)\n"
			"\t\t_ : _ = std.block_result(d)\n"
			"\t}\n"
			"\tout : std.numbers.u64 = std.if(flag, lo_b, hi_b)\n"
			"\t_ : _ = std.return(out)\n"
			"}\n"
		);
		CHECK(wrote > 0 && pos + (size_t) wrote < cap, "format fn body");
		pos += (size_t) wrote;
	}
	*out_len = pos;
	return buf;
}

static int run_cold_mode(const char* tier, const char* prelude_dir) {
	uint64_t t0 = now_ns();
	doir_context_t* ctx = create_tier(tier, prelude_dir, NULL, NULL, 0u, NULL, 0u);
	uint64_t t1 = now_ns();
	double ms = (double) (t1 - t0) / 1e6;
	printf("{\"tier\":\"%s\",\"backend\":\"%s\",\"cold_startup_ms\":%.3f}\n",
		tier, doir_context_backend_name(ctx), ms);
	doir_context_destroy(ctx);
	return 0;
}

static int run_suite_mode(const char* tier, const char* prelude_dir, const char* module_root) {
	/* 1. Seed warm snapshots (`.bin.doir` buffers for Mizu/Core, `--module-root` for Full). */
	doir_context_t* seed = create_tier(tier, prelude_dir, module_root, NULL, 0u, NULL, 0u);
	uint8_t* std_bin = NULL;
	size_t std_bin_len = 0u;
	uint8_t* backend_bin = NULL;
	size_t backend_bin_len = 0u;
	if (strcmp(tier, "full") != 0) {
		CHECK(doir_export_std_bin(seed, &std_bin, &std_bin_len) == DOIR_OK, "export std bin");
	}
	if (strcmp(tier, "core") == 0) {
		CHECK(doir_export_backend_bin(seed, &backend_bin, &backend_bin_len) == DOIR_OK, "export backend bin");
	}
	const char* backend_name = doir_context_backend_name(seed);
	doir_context_destroy(seed);

	/* 2. Warm startup latency (median of 5 runs). */
	double warm_samples[5];
	for (size_t i = 0; i < 5u; ++i) {
		uint64_t t0 = now_ns();
		doir_context_t* warm = create_tier(tier, prelude_dir, module_root, std_bin, std_bin_len, backend_bin, backend_bin_len);
		uint64_t t1 = now_ns();
		warm_samples[i] = (double) (t1 - t0) / 1e6;
		doir_context_destroy(warm);
	}
	double warm_startup_ms = median_of(warm_samples, 5u);

	/* 3. 64-function load + compile_all + single-function incremental edit. */
	size_t src64_len = 0u;
	size_t edit_off = 0u;
	char* src64_a = generate_64fn_source(&src64_len, &edit_off, 132u);
	size_t src64_b_len = 0u;
	size_t edit_off_b = 0u;
	char* src64_b = generate_64fn_source(&src64_b_len, &edit_off_b, 250u);

	doir_context_t* ctx64 = create_tier(tier, prelude_dir, module_root, std_bin, std_bin_len, backend_bin, backend_bin_len);
	uint64_t t0 = now_ns();
	CHECK(doir_load_source(ctx64, "bench64.doir", src64_a, src64_len) == DOIR_OK, "load 64fn");
	uint64_t t1 = now_ns();
	CHECK(doir_compile_all(ctx64) == DOIR_OK, "compile_all 64fn");
	uint64_t t2 = now_ns();
	double load_64fn_ms = (double) (t1 - t0) / 1e6;
	double compile_64fn_ms = (double) (t2 - t1) / 1e6;
	double compile_per_fn_us = (compile_64fn_ms * 1000.0) / 64.0;

	uint64_t arg50 = 50u;
	uint64_t res64 = 0u;
	CHECK(doir_call_raw(ctx64, "fn_32", &arg50, 1u, &res64) == DOIR_OK && res64 == 182u, "fn_32(50) == 182");

	/* Single-function edit + re-JIT + call latency (median of 5 alternating edits). */
	double edit_samples[5];
	for (size_t i = 0; i < 5u; ++i) {
		bool to_b = (i % 2u) == 0u;
		const char* repl = to_b ? "250" : "132";
		const char* full_buf = to_b ? src64_b : src64_a;
		size_t full_len = to_b ? src64_b_len : src64_len;
		uint64_t expected = to_b ? 300u : 182u;

		uint64_t e0 = now_ns();
		if (strcmp(tier, "full") == 0) {
			CHECK(doir_edit_source(ctx64, "bench64.doir", edit_off, edit_off + 3u, repl, 3u) == DOIR_OK, "edit fn_32");
			CHECK(doir_compile_all(ctx64) == DOIR_OK, "recompile edited 64fn");
			CHECK(doir_call_raw(ctx64, "fn_32", &arg50, 1u, &res64) == DOIR_OK, "call edited fn_32");
		} else {
			CHECK(doir_load_source(ctx64, "bench64.doir", full_buf, full_len) == DOIR_OK, "reload 64fn");
			CHECK(doir_compile_all(ctx64) == DOIR_OK, "recompile_all 64fn");
			CHECK(doir_call_raw(ctx64, "fn_32", &arg50, 1u, &res64) == DOIR_OK, "call reloaded fn_32");
		}
		uint64_t e1 = now_ns();
		CHECK(res64 == expected, "edited fn_32 answer matches");
		edit_samples[i] = (double) (e1 - e0) / 1e6;
	}
	double edit_rejit_ms = median_of(edit_samples, 5u);
	doir_context_destroy(ctx64);
	free(src64_a);
	free(src64_b);

	/* 4. Dispatch latency & hot compute workloads. */
	size_t hot_len = (sizeof(HOT_WORKLOAD_A) - 1u) + (sizeof(HOT_WORKLOAD_B) - 1u);
	char* hot_src = (char*) malloc(hot_len + 1u);
	CHECK(hot_src != NULL, "alloc hot workload");
	memcpy(hot_src, HOT_WORKLOAD_A, sizeof(HOT_WORKLOAD_A) - 1u);
	memcpy(hot_src + (sizeof(HOT_WORKLOAD_A) - 1u), HOT_WORKLOAD_B, sizeof(HOT_WORKLOAD_B));
	doir_context_t* hot = create_tier(tier, prelude_dir, module_root, std_bin, std_bin_len, backend_bin, backend_bin_len);
	CHECK(doir_load_source(hot, "hot.doir", hot_src, hot_len) == DOIR_OK, "load hot workload");
	free(hot_src);
	CHECK(doir_compile_all(hot) == DOIR_OK, "compile hot workload");

	u64_u64_fn add1_fn = ptr_to_u64_1(doir_address_of(hot, "add1"));
	u64_u64_fn fib_fn = ptr_to_u64_1(doir_address_of(hot, "fib"));
	u64_u64_fn sum_fn = ptr_to_u64_1(doir_address_of(hot, "sum_to"));
	u64_u64_fn collatz_fn = ptr_to_u64_1(doir_address_of(hot, "collatz_sum"));
	CHECK(add1_fn != NULL && fib_fn != NULL && sum_fn != NULL && collatz_fn != NULL, "address_of hot fns");

	/* Warmup */
	CHECK(add1_fn(41u) == 42u, "warmup add1");
	CHECK(fib_fn(20u) == 6765u, "warmup fib(20)");
	CHECK(sum_fn(1000u) == 499500u, "warmup sum_to(1000)");
	CHECK(collatz_fn(100u) == 3142u, "warmup collatz_sum(100)");

	const size_t dispatch_iters = 200000u;
	uint64_t acc = 0u;
	doir_value_t d_in = doir_val_u64(0u);
	doir_value_t d_out = doir_val_void();
	t0 = now_ns();
	for (size_t i = 0; i < dispatch_iters; ++i) {
		d_in.as.u64 = (uint64_t) i;
		doir_call(hot, "add1", &d_in, 1u, &d_out);
		acc += d_out.as.u64;
	}
	t1 = now_ns();
	double dispatch_call_ns = (double) (t1 - t0) / (double) dispatch_iters;

	t0 = now_ns();
	for (size_t i = 0; i < dispatch_iters; ++i) {
		uint64_t r_in = (uint64_t) i;
		uint64_t r_out = 0u;
		doir_call_raw(hot, "add1", &r_in, 1u, &r_out);
		acc += r_out;
	}
	t1 = now_ns();
	double dispatch_call_raw_ns = (double) (t1 - t0) / (double) dispatch_iters;

	t0 = now_ns();
	for (size_t i = 0; i < dispatch_iters; ++i) {
		acc += add1_fn((uint64_t) i);
	}
	t1 = now_ns();
	double dispatch_address_of_ns = (double) (t1 - t0) / (double) dispatch_iters;
	CHECK(acc > 0u, "prevent dead-code elimination");

	double fib26_samples[3];
	for (size_t i = 0; i < 3u; ++i) {
		t0 = now_ns();
		uint64_t ans = fib_fn(26u);
		t1 = now_ns();
		CHECK(ans == 121393u, "fib(26) == 121393");
		fib26_samples[i] = (double) (t1 - t0) / 1e6;
	}
	double fib26_ms = median_of(fib26_samples, 3u);

	double fib30_samples[3];
	for (size_t i = 0; i < 3u; ++i) {
		t0 = now_ns();
		uint64_t ans = fib_fn(30u);
		t1 = now_ns();
		CHECK(ans == 832040u, "fib(30) == 832040");
		fib30_samples[i] = (double) (t1 - t0) / 1e6;
	}
	double fib30_ms = median_of(fib30_samples, 3u);

	double sum_samples[3];
	for (size_t i = 0; i < 3u; ++i) {
		t0 = now_ns();
		uint64_t ans = sum_fn(5000000u);
		t1 = now_ns();
		CHECK(ans == 12499997500000ull, "sum_to(5M) exact");
		sum_samples[i] = (double) (t1 - t0) / 1e6;
	}
	double sum_5m_ms = median_of(sum_samples, 3u);

	double collatz_samples[3];
	uint64_t collatz_ans = 0u;
	for (size_t i = 0; i < 3u; ++i) {
		t0 = now_ns();
		collatz_ans = collatz_fn(50000u);
		t1 = now_ns();
		CHECK(collatz_ans == 5025114u, "collatz_sum(50k) == 5025114");
		collatz_samples[i] = (double) (t1 - t0) / 1e6;
	}
	double collatz_50k_ms = median_of(collatz_samples, 3u);

	printf(
		"{\"tier\":\"%s\",\"backend\":\"%s\","
		"\"warm_startup_ms\":%.3f,"
		"\"load_64fn_ms\":%.3f,"
		"\"compile_64fn_ms\":%.3f,"
		"\"compile_per_fn_us\":%.1f,"
		"\"edit_rejit_ms\":%.3f,"
		"\"dispatch_call_ns\":%.1f,"
		"\"dispatch_call_raw_ns\":%.1f,"
		"\"dispatch_address_of_ns\":%.1f,"
		"\"fib26_ms\":%.3f,"
		"\"fib30_ms\":%.3f,"
		"\"sum_5m_ms\":%.3f,"
		"\"collatz_50k_ms\":%.3f}\n",
		tier,
		backend_name,
		warm_startup_ms,
		load_64fn_ms,
		compile_64fn_ms,
		compile_per_fn_us,
		edit_rejit_ms,
		dispatch_call_ns,
		dispatch_call_raw_ns,
		dispatch_address_of_ns,
		fib26_ms,
		fib30_ms,
		sum_5m_ms,
		collatz_50k_ms
	);

	doir_context_destroy(hot);
	doir_free_bytes(std_bin);
	doir_free_bytes(backend_bin);
	return 0;
}

int main(int argc, char** argv) {
	const char* mode = "suite";
	const char* tier = "mizu";
	const char* prelude_dir = ".";
	const char* module_root = NULL;

	for (int i = 1; i < argc; ++i) {
		if (strncmp(argv[i], "--mode=", 7) == 0) {
			mode = argv[i] + 7;
		} else if (strncmp(argv[i], "--tier=", 7) == 0) {
			tier = argv[i] + 7;
		} else if (strncmp(argv[i], "--prelude-dir=", 14) == 0) {
			prelude_dir = argv[i] + 14;
		} else if (strncmp(argv[i], "--module-root=", 14) == 0) {
			module_root = argv[i] + 14;
		}
	}

	if (strcmp(mode, "cold") == 0) {
		return run_cold_mode(tier, prelude_dir);
	}
	return run_suite_mode(tier, prelude_dir, module_root);
}
