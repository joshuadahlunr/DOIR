/*
 * Standalone DOIRcore CI JIT performance harness (`roadmap.md` Phase 13).
 * Measures Mizu JIT and Core JIT cold/warm startup, 64-function compile time,
 * `doir_address_of` dispatch latency, and hot execution (`fib(26)`, `sum_to(2M)`).
 */
#define _POSIX_C_SOURCE 200809L

#include "doir_core.h"

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define CHECK(cond, label)                                                     \
	do {                                                                   \
		if (!(cond)) {                                                 \
			fprintf(stderr, "jit_budget FAIL (%s:%d): %s\n",       \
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
	const uint8_t* std_bin,
	size_t std_bin_len,
	const uint8_t* backend_bin,
	size_t backend_bin_len
) {
	doir_options_t opts;
	doir_options_init(&opts);
	opts.prelude_dir = prelude_dir;
	opts.std_bin_bytes = std_bin;
	opts.std_bin_len = std_bin_len;
	opts.backend_bin_bytes = backend_bin;
	opts.backend_bin_len = backend_bin_len;
	opts.disable_lowering_provenance = true;

	doir_context_t* ctx = NULL;
	if (strcmp(tier, "core") == 0) {
		CHECK(doir_core_jit_create(&opts, &ctx) == DOIR_OK && ctx != NULL, "create Core JIT");
	} else {
		CHECK(doir_mizu_jit_create(&opts, &ctx) == DOIR_OK && ctx != NULL, "create Mizu JIT");
	}
	return ctx;
}

static const char WORKLOAD[] =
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

static char* generate_64fn(size_t* out_len) {
	size_t cap = 65536u;
	char* buf = (char*) malloc(cap);
	CHECK(buf != NULL, "alloc 64fn");
	size_t pos = 0u;
	for (size_t i = 0; i < 64u; ++i) {
		int wrote = snprintf(
			buf + pos,
			cap - pos,
			"fn_%zu : (x: std.numbers.u64) -> std.numbers.u64 = {\n"
			"\tk_c : std.numbers.u64 = %zu\n"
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
			"}\n",
			i,
			100u + i
		);
		CHECK(wrote > 0 && pos + (size_t) wrote < cap, "format fn");
		pos += (size_t) wrote;
	}
	*out_len = pos;
	return buf;
}

int main(int argc, char** argv) {
	const char* mode = "suite";
	const char* tier = "mizu";
	const char* prelude_dir = "..";

	for (int i = 1; i < argc; ++i) {
		if (strncmp(argv[i], "--mode=", 7) == 0) {
			mode = argv[i] + 7;
		} else if (strncmp(argv[i], "--tier=", 7) == 0) {
			tier = argv[i] + 7;
		} else if (strncmp(argv[i], "--prelude-dir=", 14) == 0) {
			prelude_dir = argv[i] + 14;
		}
	}

	if (strcmp(mode, "supported") == 0) {
		printf("{\"core_supported\":%s}\n", doir_core_jit_supported() ? "true" : "false");
		return 0;
	}

	if (strcmp(mode, "cold") == 0) {
		uint64_t t0 = now_ns();
		doir_context_t* ctx = create_tier(tier, prelude_dir, NULL, 0u, NULL, 0u);
		uint64_t t1 = now_ns();
		printf("{\"cold_startup_ms\":%.3f}\n", (double) (t1 - t0) / 1e6);
		doir_context_destroy(ctx);
		return 0;
	}

	doir_context_t* seed = create_tier(tier, prelude_dir, NULL, 0u, NULL, 0u);
	uint8_t* std_bin = NULL;
	size_t std_bin_len = 0u;
	uint8_t* backend_bin = NULL;
	size_t backend_bin_len = 0u;
	CHECK(doir_export_std_bin(seed, &std_bin, &std_bin_len) == DOIR_OK, "export std bin");
	if (strcmp(tier, "core") == 0) {
		CHECK(doir_export_backend_bin(seed, &backend_bin, &backend_bin_len) == DOIR_OK, "export backend bin");
	}
	doir_context_destroy(seed);

	double warm_samples[3];
	for (size_t i = 0; i < 3u; ++i) {
		uint64_t t0 = now_ns();
		doir_context_t* warm = create_tier(tier, prelude_dir, std_bin, std_bin_len, backend_bin, backend_bin_len);
		uint64_t t1 = now_ns();
		warm_samples[i] = (double) (t1 - t0) / 1e6;
		doir_context_destroy(warm);
	}
	double warm_startup_ms = median_of(warm_samples, 3u);

	size_t src64_len = 0u;
	char* src64 = generate_64fn(&src64_len);
	doir_context_t* ctx64 = create_tier(tier, prelude_dir, std_bin, std_bin_len, backend_bin, backend_bin_len);
	CHECK(doir_load_source(ctx64, "b64.doir", src64, src64_len) == DOIR_OK, "load 64fn");
	uint64_t c0 = now_ns();
	CHECK(doir_compile_all(ctx64) == DOIR_OK, "compile_all 64fn");
	uint64_t c1 = now_ns();
	double compile_64fn_ms = (double) (c1 - c0) / 1e6;
	double compile_per_fn_us = (compile_64fn_ms * 1000.0) / 64.0;
	doir_context_destroy(ctx64);
	free(src64);

	doir_context_t* hot = create_tier(tier, prelude_dir, std_bin, std_bin_len, backend_bin, backend_bin_len);
	CHECK(doir_load_source(hot, "hot.doir", WORKLOAD, sizeof(WORKLOAD) - 1u) == DOIR_OK, "load workload");
	CHECK(doir_compile_all(hot) == DOIR_OK, "compile workload");
	u64_u64_fn add1_fn = ptr_to_u64_1(doir_address_of(hot, "add1"));
	u64_u64_fn fib_fn = ptr_to_u64_1(doir_address_of(hot, "fib"));
	u64_u64_fn sum_fn = ptr_to_u64_1(doir_address_of(hot, "sum_to"));
	CHECK(add1_fn != NULL && fib_fn != NULL && sum_fn != NULL, "address_of");
	CHECK(fib_fn(20u) == 6765u, "warmup fib");

	const size_t iters = 100000u;
	uint64_t acc = 0u;
	uint64_t d0 = now_ns();
	for (size_t i = 0; i < iters; ++i) {
		acc += add1_fn((uint64_t) i);
	}
	uint64_t d1 = now_ns();
	CHECK(acc > 0u, "use acc");
	double dispatch_address_of_ns = (double) (d1 - d0) / (double) iters;

	double fib_samples[3];
	for (size_t i = 0; i < 3u; ++i) {
		uint64_t t0 = now_ns();
		CHECK(fib_fn(26u) == 121393u, "fib(26)");
		uint64_t t1 = now_ns();
		fib_samples[i] = (double) (t1 - t0) / 1e6;
	}
	double fib26_ms = median_of(fib_samples, 3u);

	double sum_samples[3];
	for (size_t i = 0; i < 3u; ++i) {
		uint64_t t0 = now_ns();
		CHECK(sum_fn(2000000u) == 1999999000000ull, "sum_to(2M)");
		uint64_t t1 = now_ns();
		sum_samples[i] = (double) (t1 - t0) / 1e6;
	}
	double sum_2m_ms = median_of(sum_samples, 3u);

	printf(
		"{\"warm_startup_ms\":%.3f,\"compile_64fn_ms\":%.3f,"
		"\"compile_per_fn_us\":%.1f,\"dispatch_address_of_ns\":%.1f,"
		"\"fib26_ms\":%.3f,\"sum_2m_ms\":%.3f}\n",
		warm_startup_ms,
		compile_64fn_ms,
		compile_per_fn_us,
		dispatch_address_of_ns,
		fib26_ms,
		sum_2m_ms
	);

	doir_context_destroy(hot);
	doir_free_bytes(std_bin);
	doir_free_bytes(backend_bin);
	return 0;
}
