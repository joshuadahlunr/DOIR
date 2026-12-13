/*
 * Portable strict C99 embedding sample for `libdoir_core` (`<doir_core.h>`).
 *
 * Exercises both **Mizu JIT** (`doir_mizu_jit_create`) and **Core JIT**
 * (`doir_core_jit_create`) across Linux, macOS, Windows, and `wasm32-wasip1`:
 *   - Disk prelude loading, warm `.bin.doir` export/reload, and pure-VFS loading
 *   - Generic stateful `doir_host_fn_t` (re-entrant C -> DOIR -> C -> DOIR + traps)
 *   - Raw `extern "C"` `doir_register_native_fn` (integer + double + pointer mutation)
 *   - `doir_call` (with strict arity/type checks), `doir_call_raw`, `doir_run_program`
 *   - Trap-safe `doir_address_of` (native C callback + div-by-zero/assert/host traps; NULL on WASI)
 *   - Cooperative `doir_set_timeout_ns` deadline traps on infinite loops
 *   - Sandboxed `std.os` default denial vs `DOIR_OS_LIVE` opt-in
 *   - Structured diagnostics and Ariadne `doir_diagnostics_text`
 */
#include "doir_core.h"

#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CHECK(cond, label)                                                     \
	do {                                                                   \
		if (!(cond)) {                                                 \
			fprintf(stderr, "embed_host FAIL (%s:%d): %s\n",       \
				__FILE__, __LINE__, (label));                  \
			exit(1);                                               \
		}                                                              \
	} while (0)

/* --- ISO C99 -pedantic function-pointer <-> void* helpers ---------------- */

typedef uint64_t (*u64_u64_fn)(uint64_t);
typedef uint64_t (*u64_u64_u64_fn)(uint64_t, uint64_t);
typedef double (*f64_3_fn)(double, double, double);
typedef void (*void_void_fn)(void);
typedef void (*void_u1_fn)(uint8_t);

static void* u64_2_to_ptr(u64_u64_u64_fn fn) {
	void* out = NULL;
	memcpy(&out, &fn, sizeof(out));
	return out;
}

static void* f64_3_to_ptr(f64_3_fn fn) {
	void* out = NULL;
	memcpy(&out, &fn, sizeof(out));
	return out;
}

#if !defined(__wasi__)
static u64_u64_fn ptr_to_u64_1(void* ptr) {
	u64_u64_fn out = NULL;
	memcpy(&out, &ptr, sizeof(out));
	return out;
}

static u64_u64_u64_fn ptr_to_u64_2(void* ptr) {
	u64_u64_u64_fn out = NULL;
	memcpy(&out, &ptr, sizeof(out));
	return out;
}

static void_void_fn ptr_to_void_0(void* ptr) {
	void_void_fn out = NULL;
	memcpy(&out, &ptr, sizeof(out));
	return out;
}

static void_u1_fn ptr_to_void_u1(void* ptr) {
	void_u1_fn out = NULL;
	memcpy(&out, &ptr, sizeof(out));
	return out;
}
#endif

/* --- host C callbacks (DOIR -> C) ---------------------------------------- */

static uint64_t native_add_bias(uint64_t left, uint64_t right) {
	return left + right + 100u;
}

static double native_fma(double a, double b, double c) {
	return a * b + c;
}

typedef struct host_state {
	doir_context_t* ctx;
	uint64_t multiplier;
	uint64_t entry_hits;
} host_state_t;

static doir_status_t host_reenter_scale(
	void* userdata,
	const doir_value_t* args,
	size_t argc,
	doir_value_t* out_result,
	const char** out_error_msg,
	size_t* out_error_len
) {
	host_state_t* state = (host_state_t*) userdata;
	if (state == NULL || argc != 1) {
		return DOIR_ERR_ARITY_MISMATCH;
	}
	if (args[0].as.u64 == 999u) {
		static const char fault[] = "custom host fault";
		*out_error_msg = fault;
		*out_error_len = sizeof(fault) - 1u;
		return DOIR_ERR_TRAP;
	}
	/* Re-entrant C -> DOIR -> C -> DOIR call into `double_val`. */
	doir_value_t inner_arg = doir_val_u64(args[0].as.u64);
	doir_value_t inner_res = doir_val_void();
	doir_status_t status = doir_call(state->ctx, "double_val", &inner_arg, 1u, &inner_res);
	if (status != DOIR_OK) {
		return status;
	}
	*out_result = doir_val_u64(inner_res.as.u64 * state->multiplier);
	return DOIR_OK;
}

static doir_status_t host_bump_entry(
	void* userdata,
	const doir_value_t* args,
	size_t argc,
	doir_value_t* out_result,
	const char** out_error_msg,
	size_t* out_error_len
) {
	host_state_t* state = (host_state_t*) userdata;
	(void) out_error_msg;
	(void) out_error_len;
	if (state == NULL || argc != 1) {
		return DOIR_ERR_ARITY_MISMATCH;
	}
	state->entry_hits += args[0].as.u64;
	*out_result = doir_val_void();
	return DOIR_OK;
}

#if !defined(__wasi__)
static uint64_t apply_twice_in_c(u64_u64_fn callback, uint64_t value) {
	return callback(callback(value));
}
#endif

/* --- virtual filesystem callback for warm `.bin.doir` + `std.import` ----- */

typedef struct vfs_state {
	const char* compiler_text;
	size_t compiler_len;
	size_t vfs_hits;
} vfs_state_t;

static const char VFS_MODULE_SOURCE[] =
	"export triple : (x: std.numbers.u64) -> std.numbers.u64 = {\n"
	"\tthree_c : std.numbers.u64 = 3\n"
	"\tthree : std.numbers.u64 = std.comptime_to_runtime(three_c)\n"
	"\tp : std.numbers.u64 = std.integer.multiply(x, three)\n"
	"\t_ : _ = std.return(p)\n"
	"}\n";

static bool ends_with(const char* text, size_t len, const char* suffix) {
	size_t slen = strlen(suffix);
	if (len < slen) {
		return false;
	}
	return memcmp(text + (len - slen), suffix, slen) == 0;
}

static bool vfs_read_file(
	void* userdata,
	const char* path,
	size_t path_len,
	const char** out_data,
	size_t* out_len,
	doir_release_file_fn* out_release
) {
	vfs_state_t* vfs = (vfs_state_t*) userdata;
	*out_release = NULL;
	if (ends_with(path, path_len, "compiler.doir")) {
		vfs->vfs_hits += 1u;
		*out_data = vfs->compiler_text;
		*out_len = vfs->compiler_len;
		return true;
	}
	if (ends_with(path, path_len, "vfs_mod.doir")) {
		vfs->vfs_hits += 1u;
		*out_data = VFS_MODULE_SOURCE;
		*out_len = sizeof(VFS_MODULE_SOURCE) - 1u;
		return true;
	}
	return false;
}

static char* slurp_file(const char* path, size_t* out_len) {
	FILE* fp = fopen(path, "rb");
	if (fp == NULL) {
		return NULL;
	}
	if (fseek(fp, 0, SEEK_END) != 0) {
		fclose(fp);
		return NULL;
	}
	long size = ftell(fp);
	if (size < 0 || fseek(fp, 0, SEEK_SET) != 0) {
		fclose(fp);
		return NULL;
	}
	char* buf = (char*) malloc((size_t) size + 1u);
	if (buf == NULL) {
		fclose(fp);
		return NULL;
	}
	size_t got = fread(buf, 1u, (size_t) size, fp);
	fclose(fp);
	if (got != (size_t) size) {
		free(buf);
		return NULL;
	}
	buf[size] = '\0';
	*out_len = (size_t) size;
	return buf;
}

/* --- test script --------------------------------------------------------- */

static const char MAIN_SCRIPT[] =
	"u64_ptr : type = compiler.pointer(std.numbers.u64)\n"
	"c_add_bias : (a: std.numbers.u64, b: std.numbers.u64) -> std.numbers.u64\n"
	"c_fma : (a: std.numbers.f64, b: std.numbers.f64, c: std.numbers.f64) -> std.numbers.f64\n"
	"c_reenter : (x: std.numbers.u64) -> std.numbers.u64\n"
	"c_bump_entry : (delta: std.numbers.u64) -> void\n"
	"double_val : (x: std.numbers.u64) -> std.numbers.u64 = {\n"
	"\tsum : std.numbers.u64 = std.integer.add(x, x)\n"
	"\t_ : _ = std.return(sum)\n"
	"}\n"
	"pipeline : (a: std.numbers.u64, b: std.numbers.u64) -> std.numbers.u64 = {\n"
	"\tbiased : std.numbers.u64 = c_add_bias(a, b)\n"
	"\tscaled : std.numbers.u64 = c_reenter(biased)\n"
	"\t_ : _ = std.return(scaled)\n"
	"}\n"
	"call_fma : (a: std.numbers.f64, b: std.numbers.f64, c: std.numbers.f64) -> std.numbers.f64 = {\n"
	"\tr : std.numbers.f64 = c_fma(a, b, c)\n"
	"\t_ : _ = std.return(r)\n"
	"}\n"
	"write_slot : (p: u64_ptr, v: std.numbers.u64) -> std.numbers.u64 = {\n"
	"\tprev : std.numbers.u64 = std.pointers.load(p)\n"
	"\t_ : std.numbers.u64 = std.pointers.store(p, v)\n"
	"\t_ : _ = std.return(prev)\n"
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
	"div_fn : (a: std.numbers.u64, b: std.numbers.u64) -> std.numbers.u64 = {\n"
	"\tq : std.numbers.u64 = std.integer.divide(a, b)\n"
	"\t_ : _ = std.return(q)\n"
	"}\n"
	"assert_fn : (ok: std.u1) -> void = {\n"
	"\tmsg : std.c_string = \"expected true\"\n"
	"\t_ : void = std.diagnostics.assert(ok, msg)\n"
	"\t_ : _ = std.return(std.nothing)\n"
	"}\n"
	"call_host : (x: std.numbers.u64) -> std.numbers.u64 = {\n"
	"\tr : std.numbers.u64 = c_reenter(x)\n"
	"\t_ : _ = std.return(r)\n"
	"}\n"
	"spin : () -> void = {\n"
	"\tcond : block = {\n"
	"\t\tt : std.u1 = 1\n"
	"\t\ttr : std.u1 = std.comptime_to_runtime(t)\n"
	"\t\t_ : _ = std.block_result(tr)\n"
	"\t}\n"
	"\tbody : block = {\n"
	"\t\t_ : _ = std.block_result(std.nothing)\n"
	"\t}\n"
	"\t_ : void = std.while(cond, body)\n"
	"\t_ : _ = std.return(std.nothing)\n"
	"}\n"
	"try_stdout : () -> std.os.result = {\n"
	"\th : std.os.result = std.os.files.standard_output()\n"
	"\t_ : _ = std.return(h)\n"
	"}\n"
	"entry_delta_c : std.numbers.u64 = 17\n"
	"entry_delta : std.numbers.u64 = std.comptime_to_runtime(entry_delta_c)\n"
	"_ : void = c_bump_entry(entry_delta)\n";

int main(int argc, char** argv) {
	const char* tier_arg = "mizu";
	const char* prelude_dir = "..";

#if !defined(__wasi__)
	tier_arg = doir_core_jit_supported() ? "core" : "mizu";
#endif

	for (int i = 1; i < argc; ++i) {
		if (strncmp(argv[i], "--tier=", 7) == 0) {
			tier_arg = argv[i] + 7;
		} else if (strncmp(argv[i], "--prelude-dir=", 14) == 0) {
			prelude_dir = argv[i] + 14;
		}
	}

	bool want_core = strcmp(tier_arg, "core") == 0;

	doir_options_t opts;
	doir_options_init(&opts);
	opts.prelude_dir = prelude_dir;

	doir_context_t* ctx = NULL;
	doir_status_t st = want_core
		? doir_core_jit_create(&opts, &ctx)
		: doir_mizu_jit_create(&opts, &ctx);
	CHECK(st == DOIR_OK && ctx != NULL, "create context");
	CHECK(doir_context_tier(ctx) == (want_core ? DOIR_JIT_CORE : DOIR_JIT_MIZU), "tier matches");

	host_state_t hstate;
	hstate.ctx = ctx;
	hstate.multiplier = 3u;
	hstate.entry_hits = 0u;

	CHECK(doir_register_native_fn(ctx, "c_add_bias", u64_2_to_ptr(native_add_bias)) == DOIR_OK, "register c_add_bias");
	CHECK(doir_register_native_fn(ctx, "c_fma", f64_3_to_ptr(native_fma)) == DOIR_OK, "register c_fma");
	CHECK(doir_register_host_fn(ctx, "c_reenter", host_reenter_scale, &hstate) == DOIR_OK, "register c_reenter");
	CHECK(doir_register_host_fn(ctx, "c_bump_entry", host_bump_entry, &hstate) == DOIR_OK, "register c_bump_entry");

	st = doir_load_source(ctx, "embed_main.doir", MAIN_SCRIPT, sizeof(MAIN_SCRIPT) - 1u);
	if (st != DOIR_OK) {
		char* diag = doir_diagnostics_text(ctx, false);
		if (diag != NULL) {
			fprintf(stderr, "%s\n", diag);
			doir_free_string(diag);
		}
	}
	CHECK(st == DOIR_OK, "load main script");
	CHECK(doir_has_function(ctx, "pipeline"), "has pipeline");
	CHECK(doir_has_function(ctx, "fib"), "has fib");
	CHECK(!doir_has_function(ctx, "nonexistent"), "absent fn returns false");

	/* 1. Tagged doir_call + re-entrant host callback + native C callback */
	doir_value_t p_args[2] = { doir_val_u64(5u), doir_val_u64(7u) };
	doir_value_t res = doir_val_void();
	CHECK(doir_call(ctx, "pipeline", p_args, 2u, &res) == DOIR_OK, "call pipeline");
	CHECK(res.kind == DOIR_VAL_U64 && res.as.u64 == 672u, "pipeline(5, 7) == (5+7+100)*2*3 == 672");
	CHECK(doir_call(ctx, "pipeline", p_args, 1u, &res) == DOIR_ERR_ARITY_MISMATCH, "arity mismatch");
	doir_value_t bad_args[2] = { doir_val_f64(1.0), doir_val_u64(2u) };
	CHECK(doir_call(ctx, "pipeline", bad_args, 2u, &res) == DOIR_ERR_TYPE_MISMATCH, "type mismatch");

	/* 2. Floating-point raw native callback */
	doir_value_t f_args[3] = { doir_val_f64(2.5), doir_val_f64(4.0), doir_val_f64(1.25) };
	CHECK(doir_call(ctx, "call_fma", f_args, 3u, &res) == DOIR_OK, "call call_fma");
	CHECK(res.kind == DOIR_VAL_F64 && fabs(res.as.f64 - 11.25) < 1e-12, "call_fma == 11.25");

	/* 3. Raw pointer mutation from DOIR into C memory */
	uint64_t c_slot = 41u;
	doir_value_t ptr_args[2] = { doir_val_ptr(&c_slot), doir_val_u64(99u) };
	CHECK(doir_call(ctx, "write_slot", ptr_args, 2u, &res) == DOIR_OK, "call write_slot");
	CHECK(res.as.u64 == 41u && c_slot == 99u, "write_slot swapped 41 -> 99");

	/* 4. Zero-overhead doir_call_raw & doir_run_program */
	uint64_t fib_arg = 20u;
	uint64_t fib_raw = 0u;
	CHECK(doir_call_raw(ctx, "fib", &fib_arg, 1u, &fib_raw) == DOIR_OK, "call_raw fib(20)");
	CHECK(fib_raw == 6765u, "fib(20) == 6765");
	CHECK(doir_run_program(ctx, &res) == DOIR_OK, "run_program L-Entry");
	CHECK(hstate.entry_hits == 17u, "L-Entry invoked host callback");

	/* 5. Sandboxed std.os default vs DOIR_OS_LIVE opt-in */
	doir_value_t fd_res = doir_val_void();
	CHECK(doir_call(ctx, "try_stdout", NULL, 0u, &fd_res) == DOIR_OK, "sandboxed try_stdout");
	int64_t denied_fd = fd_res.kind == DOIR_VAL_I32 ? (int64_t) fd_res.as.i32 : fd_res.as.i64;
	CHECK(denied_fd < 0, "sandbox denies stdout by default");
	CHECK(doir_set_os_policy(ctx, DOIR_OS_LIVE) == DOIR_OK, "enable DOIR_OS_LIVE");
	CHECK(doir_call(ctx, "try_stdout", NULL, 0u, &fd_res) == DOIR_OK, "live try_stdout");
	int64_t live_fd = fd_res.kind == DOIR_VAL_I32 ? (int64_t) fd_res.as.i32 : fd_res.as.i64;
	CHECK(live_fd >= 0, "live policy allows stdout");

	/* 6. Trap-safe doir_address_of (libffi closure on Mizu, W^X RX on Core, NULL on WASI) */
	void* raw_fib = doir_address_of(ctx, "fib");
#if defined(__wasi__)
	CHECK(raw_fib == NULL, "WASI doir_address_of returns NULL");
#else
	CHECK(raw_fib != NULL, "native doir_address_of(fib) non-NULL");
	u64_u64_fn fib_fn = ptr_to_u64_1(raw_fib);
	CHECK(fib_fn(20u) == 6765u, "direct C call fib_fn(20) == 6765");

	void* raw_double = doir_address_of(ctx, "double_val");
	CHECK(raw_double != NULL, "native doir_address_of(double_val) non-NULL");
	CHECK(apply_twice_in_c(ptr_to_u64_1(raw_double), 7u) == 28u, "DOIR fn passed as C callback");

	void* raw_div = doir_address_of(ctx, "div_fn");
	CHECK(raw_div != NULL, "doir_address_of(div_fn)");
	CHECK(ptr_to_u64_2(raw_div)(10u, 0u) == 0u, "trapped direct div_fn(10, 0) returns 0");
	CHECK(doir_last_trap(ctx).code == DOIR_TRAP_UNDEFINED_OP, "div-by-zero trap recorded");
	doir_clear_trap(ctx);
	CHECK(doir_last_trap(ctx).code == DOIR_TRAP_NONE, "clear_trap resets state");

	void* raw_assert = doir_address_of(ctx, "assert_fn");
	CHECK(raw_assert != NULL, "doir_address_of(assert_fn)");
	ptr_to_void_u1(raw_assert)(0u);
	doir_trap_t assert_trap = doir_last_trap(ctx);
	CHECK(assert_trap.code == DOIR_TRAP_ASSERTION && assert_trap.message_len > 0u, "assert trap recorded");
	doir_clear_trap(ctx);

	void* raw_host = doir_address_of(ctx, "call_host");
	CHECK(raw_host != NULL, "doir_address_of(call_host)");
	CHECK(ptr_to_u64_1(raw_host)(999u) == 0u, "trapped direct host callback returns 0");
	doir_trap_t host_trap = doir_last_trap(ctx);
	CHECK(host_trap.code == DOIR_TRAP_HOOK_FAILED, "host trap code recorded");
	CHECK(host_trap.message != NULL && strstr(host_trap.message, "custom host fault") != NULL, "host trap message preserved");
	doir_clear_trap(ctx);
#endif

	/* 7. Cooperative timeout on infinite loop (via doir_call and native doir_address_of) */
	CHECK(doir_set_timeout_ns(ctx, 40ull * 1000ull * 1000ull) == DOIR_OK, "set 40ms timeout");
	CHECK(doir_call(ctx, "spin", NULL, 0u, NULL) == DOIR_ERR_TRAP, "spin traps via doir_call");
	CHECK(doir_last_trap(ctx).code == DOIR_TRAP_TIMEOUT, "spin records DOIR_TRAP_TIMEOUT");
	doir_clear_trap(ctx);
#if !defined(__wasi__)
	void* raw_spin = doir_address_of(ctx, "spin");
	CHECK(raw_spin != NULL, "doir_address_of(spin)");
	ptr_to_void_0(raw_spin)();
	CHECK(doir_last_trap(ctx).code == DOIR_TRAP_TIMEOUT, "direct address_of(spin) enforces timeout");
	doir_clear_trap(ctx);
#endif
	CHECK(doir_set_timeout_ns(ctx, 0u) == DOIR_OK, "disable timeout");

	/* 8. Warm `.bin.doir` export/reload + pure-VFS context (zero disk reads for std.import) */
	uint8_t* std_bin = NULL;
	size_t std_bin_len = 0u;
	CHECK(doir_export_std_bin(ctx, &std_bin, &std_bin_len) == DOIR_OK, "export std .bin.doir");
	CHECK(std_bin != NULL && std_bin_len > 32u, "std .bin.doir non-empty");

	uint8_t* backend_bin = NULL;
	size_t backend_bin_len = 0u;
	if (want_core) {
		CHECK(doir_export_backend_bin(ctx, &backend_bin, &backend_bin_len) == DOIR_OK, "export backend .bin.doir");
		CHECK(backend_bin != NULL && backend_bin_len > 32u, "backend .bin.doir non-empty");
	}

	char compiler_path[512];
	snprintf(compiler_path, sizeof(compiler_path), "%s/reference/compiler.doir", prelude_dir);
	size_t compiler_len = 0u;
	char* compiler_text = slurp_file(compiler_path, &compiler_len);
	CHECK(compiler_text != NULL, "read compiler.doir for VFS");

	vfs_state_t vfs;
	vfs.compiler_text = compiler_text;
	vfs.compiler_len = compiler_len;
	vfs.vfs_hits = 0u;

	doir_options_t warm_opts;
	doir_options_init(&warm_opts);
	warm_opts.std_bin_bytes = std_bin;
	warm_opts.std_bin_len = std_bin_len;
	warm_opts.backend_bin_bytes = backend_bin;
	warm_opts.backend_bin_len = backend_bin_len;
	warm_opts.read_file = vfs_read_file;
	warm_opts.read_file_userdata = &vfs;

	doir_context_t* warm_ctx = NULL;
	st = want_core
		? doir_core_jit_create(&warm_opts, &warm_ctx)
		: doir_mizu_jit_create(&warm_opts, &warm_ctx);
	CHECK(st == DOIR_OK && warm_ctx != NULL, "create pure-VFS warm context");

	static const char VFS_USER[] =
		"mod_path : std.c_string = \"vfs_mod.doir\"\n"
		"_ : _ = std.import(mod_path)\n"
		"use_vfs : (x: std.numbers.u64) -> std.numbers.u64 = {\n"
		"\tr : std.numbers.u64 = triple(x)\n"
		"\t_ : _ = std.return(r)\n"
		"}\n";
	st = doir_load_source(warm_ctx, "vfs_user.doir", VFS_USER, sizeof(VFS_USER) - 1u);
	if (st != DOIR_OK) {
		char* diag = doir_diagnostics_text(warm_ctx, false);
		if (diag != NULL) {
			fprintf(stderr, "%s\n", diag);
			doir_free_string(diag);
		}
	}
	CHECK(st == DOIR_OK, "load VFS import script");
	CHECK(vfs.vfs_hits >= 2u, "VFS served both compiler.doir and vfs_mod.doir");
	doir_value_t varg = doir_val_u64(1000u);
	CHECK(doir_call(warm_ctx, "use_vfs", &varg, 1u, &res) == DOIR_OK, "call use_vfs");
	CHECK(res.as.u64 == 3000u, "vfs_mod.triple(1000) == 3000");

	/* 9. Ariadne diagnostics on semantic error */
	static const char BAD_SRC[] = "bad : std.u8 = missing_identifier\n";
	CHECK(doir_load_source(warm_ctx, "broken.doir", BAD_SRC, sizeof(BAD_SRC) - 1u) == DOIR_ERR_SEMANTIC, "semantic error status");
	CHECK(doir_diagnostic_count(warm_ctx) >= 1u, "diagnostic count >= 1");
	doir_diagnostic_t d0;
	CHECK(doir_diagnostic_at(warm_ctx, 0u, &d0) == DOIR_OK && d0.line == 1u, "diagnostic line == 1");
	char* report = doir_diagnostics_text(warm_ctx, false);
	CHECK(report != NULL && strstr(report, "broken.doir") != NULL, "Ariadne report contains filename");
	doir_free_string(report);

	/* 10. Programmatic IR builder (`doir_builder_*`, zero DOIR source parsing) */
	doir_context_t* builder_ctx = NULL;
	st = want_core
		? doir_core_jit_create(&warm_opts, &builder_ctx)
		: doir_mizu_jit_create(&warm_opts, &builder_ctx);
	CHECK(st == DOIR_OK && builder_ctx != NULL, "create builder context");
	doir_entity_t broot = doir_builder_root(builder_ctx);
	doir_entity_t u64_ty = doir_builder_lookup(builder_ctx, "std.numbers.u64");
	doir_entity_t add_fn = doir_builder_lookup(builder_ctx, "std.integer.add");
	doir_entity_t ret_fn = doir_builder_lookup(builder_ctx, "std.return");
	CHECK(broot != DOIR_INVALID_ENTITY && u64_ty != DOIR_INVALID_ENTITY, "builder root & u64 type");
	CHECK(add_fn != DOIR_INVALID_ENTITY && ret_fn != DOIR_INVALID_ENTITY, "builder add & return lookup");
	doir_entity_t fn_ty = doir_builder_create_function_type(builder_ctx, broot, DOIR_INVALID_ENTITY, "sum_t", u64_ty);
	doir_entity_t pa = doir_builder_create_parameter(builder_ctx, fn_ty, "a", u64_ty);
	doir_entity_t pb = doir_builder_create_parameter(builder_ctx, fn_ty, "b", u64_ty);
	doir_entity_t bfn = doir_builder_create_function(builder_ctx, broot, DOIR_INVALID_ENTITY, "builder_sum", fn_ty);
	doir_entity_t add_call = doir_builder_create_call(builder_ctx, bfn, DOIR_INVALID_ENTITY, u64_ty, add_fn);
	CHECK(doir_builder_append_argument(builder_ctx, add_call, pa) == add_call, "builder append arg a");
	CHECK(doir_builder_append_argument(builder_ctx, add_call, pb) == add_call, "builder append arg b");
	doir_entity_t ret_call = doir_builder_create_call(builder_ctx, bfn, DOIR_INVALID_ENTITY, u64_ty, ret_fn);
	CHECK(doir_builder_append_argument(builder_ctx, ret_call, add_call) == ret_call, "builder append ret");
	CHECK(doir_builder_finish(builder_ctx) == DOIR_OK, "builder_finish ok");
	doir_value_t bargs[2] = { doir_val_u64(19u), doir_val_u64(23u) };
	CHECK(doir_call(builder_ctx, "builder_sum", bargs, 2u, &res) == DOIR_OK, "call builder_sum");
	CHECK(res.kind == DOIR_VAL_U64 && res.as.u64 == 42u, "builder_sum(19, 23) == 42");
	doir_context_destroy(builder_ctx);

	printf("embed_host [%s/%s]: ok (fib20=%llu, pipeline=%llu, vfs_hits=%zu)\n",
		tier_arg,
		doir_context_backend_name(ctx),
		(unsigned long long) fib_raw,
		(unsigned long long) 672u,
		vfs.vfs_hits);

	doir_context_destroy(warm_ctx);
	doir_free_bytes(std_bin);
	doir_free_bytes(backend_bin);
	free(compiler_text);
	doir_context_destroy(ctx);
	return 0;
}
