/*
 * Portable strict C99 embedding sample for **Full JIT** (`libdoir`, `<doir.h>`).
 *
 * Exercises:
 *   - Full `P-Full` query compiler (`doir_full_jit_create`, `--module-root` cache)
 *   - Host callbacks (`doir_register_host_fn` + `doir_register_native_fn`)
 *   - Incremental byte-range `doir_edit_source` and full-buffer `doir_reload_source`
 *     re-JIT, verifying cached `doir_address_of` pointers pick up recompiled code
 *   - Custom `P-Full` compiler tower (`compiler.levels.make`, `bind_pass`,
 *     `until_stable(depth_first(...))`, `compiler.levels.lower_to`)
 *   - `compiler.jit_backend(targets.mizu)` override parity
 *   - Sandboxed `std.os`, cooperative timeout, and Ariadne diagnostics
 */
#include "doir.h"

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CHECK(cond, label)                                                     \
	do {                                                                   \
		if (!(cond)) {                                                 \
			fprintf(stderr, "full_embed_host FAIL (%s:%d): %s\n",  \
				__FILE__, __LINE__, (label));                  \
			exit(1);                                               \
		}                                                              \
	} while (0)

typedef uint64_t (*u64_u64_fn)(uint64_t);

static void* u64_1_to_ptr(u64_u64_fn fn) {
	void* out = NULL;
	memcpy(&out, &fn, sizeof(out));
	return out;
}

static u64_u64_fn ptr_to_u64_1(void* ptr) {
	u64_u64_fn out = NULL;
	memcpy(&out, &ptr, sizeof(out));
	return out;
}

static uint64_t native_bonus(uint64_t x) {
	return x + 1000u;
}

static doir_status_t host_mul(
	void* userdata,
	const doir_value_t* args,
	size_t argc,
	doir_value_t* out_result,
	const char** out_error_msg,
	size_t* out_error_len
) {
	(void) out_error_msg;
	(void) out_error_len;
	if (argc != 1u || userdata == NULL) {
		return DOIR_ERR_ARITY_MISMATCH;
	}
	uint64_t factor = *(const uint64_t*) userdata;
	*out_result = doir_val_u64(args[0].as.u64 * factor);
	return DOIR_OK;
}

/*
 * Native C99 `I-Language` frontend parsing `fn <name>(x) = x + <N>;`
 * directly into DOIR ECRS IR via `doir_builder_create_lookup_*`.
 */
static doir_status_t mini_c_frontend(
	void* userdata,
	doir_context_t* ctx,
	const char* source,
	size_t source_len,
	const char* file_path,
	uint32_t base_byte_offset,
	uint32_t base_line,
	uint32_t base_column,
	doir_entity_t target_block,
	doir_entity_t insert_before
) {
	(void) userdata;
	(void) file_path;
	(void) base_byte_offset;
	(void) base_line;
	(void) base_column;

	size_t i = 0u;
	while (i < source_len) {
		while (i < source_len && (source[i] == ' ' || source[i] == '\t' || source[i] == '\n' || source[i] == '\r')) {
			++i;
		}
		if (i >= source_len) {
			break;
		}
		if (i + 3u > source_len || memcmp(source + i, "fn ", 3u) != 0) {
			return DOIR_ERR_PARSE;
		}
		i += 3u;
		while (i < source_len && source[i] == ' ') {
			++i;
		}
		char fn_name[64];
		size_t name_len = 0u;
		while (i < source_len && source[i] != '(' && source[i] != ' ' && name_len + 1u < sizeof(fn_name)) {
			fn_name[name_len++] = source[i++];
		}
		fn_name[name_len] = '\0';
		while (i < source_len && source[i] != '+') {
			++i;
		}
		if (i >= source_len) {
			return DOIR_ERR_PARSE;
		}
		++i;
		while (i < source_len && source[i] == ' ') {
			++i;
		}
		char lit_buf[32];
		size_t lit_len = 0u;
		while (i < source_len && source[i] >= '0' && source[i] <= '9' && lit_len + 1u < sizeof(lit_buf)) {
			lit_buf[lit_len++] = source[i++];
		}
		lit_buf[lit_len] = '\0';
		while (i < source_len && source[i] != ';') {
			++i;
		}
		if (i < source_len && source[i] == ';') {
			++i;
		}
		if (name_len == 0u || lit_len == 0u) {
			return DOIR_ERR_PARSE;
		}

		char type_name[80];
		snprintf(type_name, sizeof(type_name), "%s_t", fn_name);
		doir_entity_t fn_ty = doir_builder_create_lookup_function_type(
			ctx, target_block, insert_before, type_name, "std.numbers.u64"
		);
		if (fn_ty == DOIR_INVALID_ENTITY) {
			return DOIR_ERR_COMPILE;
		}
		if (doir_builder_create_lookup_parameter(ctx, fn_ty, "x", "std.numbers.u64", NULL) == DOIR_INVALID_ENTITY) {
			return DOIR_ERR_COMPILE;
		}
		doir_entity_t fn_blk = doir_builder_create_lookup_block(
			ctx, target_block, insert_before, fn_name, type_name
		);
		if (fn_blk == DOIR_INVALID_ENTITY) {
			return DOIR_ERR_COMPILE;
		}
		if (doir_builder_create_lookup_literal(ctx, fn_blk, DOIR_INVALID_ENTITY, "k", "std.numbers.u64", lit_buf) == DOIR_INVALID_ENTITY) {
			return DOIR_ERR_COMPILE;
		}
		doir_entity_t c2r = doir_builder_create_lookup_call(
			ctx, fn_blk, DOIR_INVALID_ENTITY, "kr", "std.numbers.u64", "std.comptime_to_runtime"
		);
		if (c2r == DOIR_INVALID_ENTITY || doir_builder_append_lookup_argument(ctx, c2r, "k") == DOIR_INVALID_ENTITY) {
			return DOIR_ERR_COMPILE;
		}
		doir_entity_t add_call = doir_builder_create_lookup_call(
			ctx, fn_blk, DOIR_INVALID_ENTITY, "sum", "std.numbers.u64", "std.integer.add"
		);
		if (add_call == DOIR_INVALID_ENTITY
			|| doir_builder_append_lookup_argument(ctx, add_call, "x") == DOIR_INVALID_ENTITY
			|| doir_builder_append_lookup_argument(ctx, add_call, "kr") == DOIR_INVALID_ENTITY) {
			return DOIR_ERR_COMPILE;
		}
		doir_entity_t ret_call = doir_builder_create_lookup_call(
			ctx, fn_blk, DOIR_INVALID_ENTITY, "_", "_", "std.return"
		);
		if (ret_call == DOIR_INVALID_ENTITY || doir_builder_append_lookup_argument(ctx, ret_call, "sum") == DOIR_INVALID_ENTITY) {
			return DOIR_ERR_COMPILE;
		}
	}
	return DOIR_OK;
}

static const char INCREMENTAL_SCRIPT[] =
	"c_bonus : (x: std.numbers.u64) -> std.numbers.u64\n"
	"c_mul : (x: std.numbers.u64) -> std.numbers.u64\n"
	"alpha : (x: std.numbers.u64) -> std.numbers.u64 = {\n"
	"\tk : std.numbers.u64 = 10\n"
	"\tkr : std.numbers.u64 = std.comptime_to_runtime(k)\n"
	"\tsum : std.numbers.u64 = std.integer.add(x, kr)\n"
	"\t_ : _ = std.return(sum)\n"
	"}\n"
	"beta : (x: std.numbers.u64) -> std.numbers.u64 = {\n"
	"\ta : std.numbers.u64 = alpha(x)\n"
	"\tb : std.numbers.u64 = c_bonus(a)\n"
	"\tc : std.numbers.u64 = c_mul(b)\n"
	"\t_ : _ = std.return(c)\n"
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
	"}\n";

static const char DSL_TOWER_SCRIPT[] =
	"dsl : namespace = {\n"
	"\tadd_ten : (x: std.numbers.u64) -> std.numbers.u64\n"
	"\tadd_twenty : (x: std.numbers.u64) -> std.numbers.u64\n"
	"\tlower_step : (entity: std.meta.entity) -> void = {\n"
	"\t\tis_c : std.u1 = std.meta.ir.is_call(entity)\n"
	"\t\tcheck_call : block = {\n"
	"\t\t\tcallee : std.meta.entity = std.meta.ir.callee(entity)\n"
	"\t\t\ttarget20 : std.meta.entity = std.meta.entity_of(add_twenty)\n"
	"\t\t\tis20 : std.u1 = std.integer.is_equal(callee, target20)\n"
	"\t\t\tstep20 : block = {\n"
	"\t\t\t\tblk : std.meta.entity = std.meta.ir.parent(entity)\n"
	"\t\t\t\tu64_t : std.meta.entity = std.meta.entity_of(std.numbers.u64)\n"
	"\t\t\t\ta10 : std.meta.entity = std.meta.entity_of(add_ten)\n"
	"\t\t\t\tzero_idx : std.numbers.u64 = 0\n"
	"\t\t\t\torig_arg : std.meta.entity = std.meta.argument(entity, zero_idx)\n"
	"\t\t\t\tinner : std.meta.entity = std.meta.ir.create_call(blk, entity, u64_t, a10)\n"
	"\t\t\t\t_ : std.meta.entity = std.meta.ir.append_argument(inner, orig_arg)\n"
	"\t\t\t\t_ : std.meta.entity = std.meta.ir.replace_callee(entity, a10)\n"
	"\t\t\t\t_ : std.meta.entity = std.meta.ir.replace_argument(entity, zero_idx, inner)\n"
	"\t\t\t\t_ : _ = std.block_result(std.nothing)\n"
	"\t\t\t}\n"
	"\t\t\tcheck10 : block = {\n"
	"\t\t\t\ttarget10 : std.meta.entity = std.meta.entity_of(add_ten)\n"
	"\t\t\t\tis10 : std.u1 = std.integer.is_equal(callee, target10)\n"
	"\t\t\t\tstep10 : block = {\n"
	"\t\t\t\t\tblk : std.meta.entity = std.meta.ir.parent(entity)\n"
	"\t\t\t\t\tu64_t : std.meta.entity = std.meta.entity_of(std.numbers.u64)\n"
	"\t\t\t\t\tten_val : std.numbers.u64 = 10\n"
	"\t\t\t\t\tten_c : std.meta.entity = std.meta.ir.create_constant(blk, entity, u64_t, ten_val)\n"
	"\t\t\t\t\tc2r : std.meta.entity = std.meta.entity_of(std.comptime_to_runtime)\n"
	"\t\t\t\t\tten_rt : std.meta.entity = std.meta.ir.create_call(blk, entity, u64_t, c2r)\n"
	"\t\t\t\t\t_ : std.meta.entity = std.meta.ir.append_argument(ten_rt, ten_c)\n"
	"\t\t\t\t\tstd_add : std.meta.entity = std.meta.entity_of(std.integer.add)\n"
	"\t\t\t\t\t_ : std.meta.entity = std.meta.ir.replace_callee(entity, std_add)\n"
	"\t\t\t\t\t_ : std.meta.entity = std.meta.ir.append_argument(entity, ten_rt)\n"
	"\t\t\t\t\t_ : _ = std.block_result(std.nothing)\n"
	"\t\t\t\t}\n"
	"\t\t\t\tskip10 : block = { _ : _ = std.block_result(std.nothing) ; }\n"
	"\t\t\t\t_ : void = std.if(is10, step10, skip10)\n"
	"\t\t\t\t_ : _ = std.block_result(std.nothing)\n"
	"\t\t\t}\n"
	"\t\t\t_ : void = std.if(is20, step20, check10)\n"
	"\t\t\t_ : _ = std.block_result(std.nothing)\n"
	"\t\t}\n"
	"\t\tskip_all : block = { _ : _ = std.block_result(std.nothing) ; }\n"
	"\t\t_ : void = std.if(is_c, check_call, skip_all)\n"
	"\t\t_ : _ = std.return(std.nothing)\n"
	"\t}\n"
	"\tpass_name : compiler.byte_pointer = \"lower_dsl\"\n"
	"\t_ : (entity: std.meta.entity) -> void = compiler.levels.bind_pass(lower_step, pass_name)\n"
	"\tsched : compiler.byte_pointer = \"until_stable(depth_first(lower_dsl))\"\n"
	"}\n"
	"dsl_level : compiler.level = compiler.levels.make(dsl)\n"
	"prog_level : compiler.level = compiler.levels.this_file()\n"
	"empty_sched : compiler.byte_pointer = \"\"\n"
	"_ : compiler.level = compiler.levels.lower_to(prog_level, dsl_level, dsl.sched)\n"
	"_ : compiler.level = compiler.levels.lower_to(dsl_level, std.level, empty_sched)\n"
	"run_dsl : (x: std.numbers.u64) -> std.numbers.u64 = {\n"
	"\tr : std.numbers.u64 = dsl.add_twenty(x)\n"
	"\t_ : _ = std.return(r)\n"
	"}\n";

static const char MIZU_OVERRIDE_SCRIPT[] =
	"_ : compiler.level = compiler.jit_backend(targets.mizu)\n"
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
	"}\n";

int main(int argc, char** argv) {
	const char* prelude_dir = ".";
	const char* module_root = NULL;

	for (int i = 1; i < argc; ++i) {
		if (strncmp(argv[i], "--prelude-dir=", 14) == 0) {
			prelude_dir = argv[i] + 14;
		} else if (strncmp(argv[i], "--module-root=", 14) == 0) {
			module_root = argv[i] + 14;
		}
	}

	doir_full_options_t opts;
	doir_full_options_init(&opts);
	opts.core.prelude_dir = prelude_dir;
	opts.module_root = module_root;

	doir_context_t* ctx = NULL;
	CHECK(doir_full_jit_create(&opts, &ctx) == DOIR_OK && ctx != NULL, "create Full JIT");
	CHECK(doir_context_tier(ctx) == DOIR_JIT_FULL, "tier == DOIR_JIT_FULL");

	uint64_t factor = 2u;
	CHECK(doir_register_native_fn(ctx, "c_bonus", u64_1_to_ptr(native_bonus)) == DOIR_OK, "register c_bonus");
	CHECK(doir_register_host_fn(ctx, "c_mul", host_mul, &factor) == DOIR_OK, "register c_mul");

	/* 1. Load incremental document and verify cached address_of across doir_edit_source! */
	CHECK(doir_load_source(ctx, "app.doir", INCREMENTAL_SCRIPT, sizeof(INCREMENTAL_SCRIPT) - 1u) == DOIR_OK, "load incremental script");
	uint64_t rev1 = doir_full_revision(ctx);
	CHECK(rev1 > 0u, "initial revision > 0");

	doir_value_t arg = doir_val_u64(5u);
	doir_value_t res = doir_val_void();
	CHECK(doir_call(ctx, "beta", &arg, 1u, &res) == DOIR_OK, "call beta before edit");
	CHECK(res.as.u64 == 2030u, "beta(5) == ((5 + 10) + 1000) * 2 == 2030");

	void* beta_ptr = doir_address_of(ctx, "beta");
	CHECK(beta_ptr != NULL, "doir_address_of(beta) non-NULL");
	u64_u64_fn beta_fn = ptr_to_u64_1(beta_ptr);
	CHECK(beta_fn(5u) == 2030u, "cached beta_fn(5) == 2030");

	uint64_t fib_in = 20u;
	uint64_t fib_out = 0u;
	CHECK(doir_call_raw(ctx, "fib", &fib_in, 1u, &fib_out) == DOIR_OK && fib_out == 6765u, "fib(20) == 6765");

	/* Edit `10` -> `25` inside `alpha` using `doir_edit_source`. */
	const char* hit10 = strstr(INCREMENTAL_SCRIPT, "10\n");
	CHECK(hit10 != NULL, "locate 10 in INCREMENTAL_SCRIPT");
	size_t off10 = (size_t) (hit10 - INCREMENTAL_SCRIPT);
	CHECK(doir_edit_source(ctx, "app.doir", off10, off10 + 2u, "25", 2u) == DOIR_OK, "doir_edit_source");
	uint64_t rev2 = doir_full_revision(ctx);
	CHECK(rev2 > rev1, "revision advanced on edit");
	CHECK(beta_fn(5u) == 2060u, "cached beta_fn(5) picks up re-JIT'd alpha -> 2060");
	CHECK(doir_call_raw(ctx, "fib", &fib_in, 1u, &fib_out) == DOIR_OK && fib_out == 6765u, "untouched fib(20) still 6765");

	/* 2. Full-file doir_reload_source */
	static const char RELOADED[] =
		"answer : (x: std.numbers.u64) -> std.numbers.u64 = {\n"
		"\tseven_c : std.numbers.u64 = 7\n"
		"\tseven : std.numbers.u64 = std.comptime_to_runtime(seven_c)\n"
		"\tr : std.numbers.u64 = std.integer.multiply(x, seven)\n"
		"\t_ : _ = std.return(r)\n"
		"}\n";
	CHECK(doir_reload_source(ctx, "app.doir", RELOADED, sizeof(RELOADED) - 1u) == DOIR_OK, "doir_reload_source");
	CHECK(doir_full_revision(ctx) > rev2, "revision advanced on reload");
	arg = doir_val_u64(6u);
	CHECK(doir_call(ctx, "answer", &arg, 1u, &res) == DOIR_OK && res.as.u64 == 42u, "reloaded answer(6) == 42");

	/* 3. Custom P-Full compiler tower (`bind_pass` + `until_stable`) */
	doir_status_t dsl_st = doir_load_source(ctx, "dsl.doir", DSL_TOWER_SCRIPT, sizeof(DSL_TOWER_SCRIPT) - 1u);
	if (dsl_st != DOIR_OK) {
		char* diag = doir_diagnostics_text(ctx, false);
		if (diag != NULL) {
			fprintf(stderr, "%s\n", diag);
			doir_free_string(diag);
		}
	}
	CHECK(dsl_st == DOIR_OK, "load custom P-Full DSL tower");
	arg = doir_val_u64(22u);
	CHECK(doir_call(ctx, "run_dsl", &arg, 1u, &res) == DOIR_OK && res.as.u64 == 42u, "run_dsl(22) == 42");
	void* dsl_ptr = doir_address_of(ctx, "run_dsl");
	CHECK(dsl_ptr != NULL && ptr_to_u64_1(dsl_ptr)(100u) == 120u, "direct address_of(run_dsl)(100) == 120");

	/* 4. `compiler.jit_backend(targets.mizu)` override */
	CHECK(doir_load_source(ctx, "mizu_override.doir", MIZU_OVERRIDE_SCRIPT, sizeof(MIZU_OVERRIDE_SCRIPT) - 1u) == DOIR_OK, "load compiler.jit_backend(mizu)");
	CHECK(strcmp(doir_context_backend_name(ctx), "mizu") == 0, "jit_backend(mizu) selects mizu backend");
	CHECK(doir_call_raw(ctx, "fib", &fib_in, 1u, &fib_out) == DOIR_OK && fib_out == 6765u, "mizu override fib(20) == 6765");

	/* 5. Native C99 `I-Language` frontend (`language "mini_c"` + whole-file `.minic`) */
	CHECK(doir_register_frontend(ctx, "mini_c", mini_c_frontend, NULL) == DOIR_OK, "register mini_c frontend");
	CHECK(doir_register_frontend_extension(ctx, ".minic", "mini_c") == DOIR_OK, "register .minic extension");

	static const char EMBEDDED_MINI_C[] =
		"language \"mini_c\" { fn add_seven(x) = x + 7; }\n"
		"call_mini : (x: std.numbers.u64) -> std.numbers.u64 = {\n"
		"\tr : std.numbers.u64 = add_seven(x)\n"
		"\t_ : _ = std.return(r)\n"
		"}\n";
	CHECK(doir_load_source(ctx, "mixed.doir", EMBEDDED_MINI_C, sizeof(EMBEDDED_MINI_C) - 1u) == DOIR_OK, "load embedded language \"mini_c\"");
	arg = doir_val_u64(35u);
	CHECK(doir_call(ctx, "call_mini", &arg, 1u, &res) == DOIR_OK && res.as.u64 == 42u, "embedded mini_c call_mini(35) == 42");

	static const char STANDALONE_MINI_C[] = "fn add_nineteen(x) = x + 19;\n";
	CHECK(doir_load_source(ctx, "standalone.minic", STANDALONE_MINI_C, sizeof(STANDALONE_MINI_C) - 1u) == DOIR_OK, "load standalone .minic file");
	arg = doir_val_u64(23u);
	CHECK(doir_call(ctx, "add_nineteen", &arg, 1u, &res) == DOIR_OK && res.as.u64 == 42u, "standalone .minic add_nineteen(23) == 42");

	/* 6. Ariadne diagnostics on bad source */
	static const char BAD[] = "bad : std.u8 = does_not_exist\n";
	CHECK(doir_load_source(ctx, "bad_full.doir", BAD, sizeof(BAD) - 1u) == DOIR_ERR_SEMANTIC, "bad source returns DOIR_ERR_SEMANTIC");
	char* report = doir_diagnostics_text(ctx, false);
	CHECK(report != NULL && strstr(report, "bad_full.doir") != NULL, "Ariadne report mentions bad_full.doir");
	doir_free_string(report);

	printf("full_embed_host [full]: ok (edit_rejit=2060, dsl=42, mizu_fib20=%llu, rev=%llu)\n",
		(unsigned long long) fib_out,
		(unsigned long long) doir_full_revision(ctx));

	doir_context_destroy(ctx);
	return 0;
}
