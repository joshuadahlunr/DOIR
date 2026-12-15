/*
 * DOIRcore C99 Embedding ABI (`libdoir_core`, `roadmap.md` Phase 13).
 *
 * Exposes a unified `doir_context_t*` handle across all three DOIR JIT tiers:
 *   - Mizu JIT (`doir_mizu_jit_create`): portable Mizu VM + libffi closures
 *     (`doir_address_of` on native OSes, NULL on wasm32-wasi).
 *   - Core JIT (`doir_core_jit_create`): P-Core waterfall + DOIR-source native
 *     x86-64 JIT (`architectures/architecture.x86.doir` + `abis/abi.x86_64.sysv.doir` + `os/os.comptime.doir` + `formats/format.jit.doir`).
 *   - Full JIT (`doir_full_jit_create`, in `<doir.h>` / `libdoir`): full P-Full
 *     query compiler + custom towers/passes + incremental re-JIT.
 *
 * Threading: one `doir_context_t*` per thread (independent contexts are
 * thread-safe; re-entrant C -> DOIR -> C -> DOIR calls on the same thread are
 * supported).
 */
#ifndef DOIR_CORE_H
#define DOIR_CORE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#if defined(_WIN32) || defined(__CYGWIN__)
#  if defined(DOIR_BUILD_SHARED)
#    define DOIR_API __declspec(dllexport)
#  elif defined(DOIR_USE_SHARED)
#    define DOIR_API __declspec(dllimport)
#  else
#    define DOIR_API
#  endif
#elif defined(__GNUC__) && __GNUC__ >= 4
#  define DOIR_API __attribute__((visibility("default")))
#else
#  define DOIR_API
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* --- opaque handle and enumerations -------------------------------------- */

typedef struct doir_context doir_context_t;

typedef enum doir_jit_tier {
	DOIR_JIT_MIZU = 0,
	DOIR_JIT_CORE = 1,
	DOIR_JIT_FULL = 2
} doir_jit_tier_t;

typedef enum doir_status {
	DOIR_OK = 0,
	DOIR_ERR_INVALID_ARG = 1,
	DOIR_ERR_UNSUPPORTED = 2,
	DOIR_ERR_PARSE = 3,
	DOIR_ERR_SEMANTIC = 4,
	DOIR_ERR_COMPILE = 5,
	DOIR_ERR_NOT_FOUND = 6,
	DOIR_ERR_ARITY_MISMATCH = 7,
	DOIR_ERR_TYPE_MISMATCH = 8,
	DOIR_ERR_TRAP = 9,
	DOIR_ERR_OOM = 10,
	DOIR_ERR_IO = 11
} doir_status_t;

typedef enum doir_trap_code {
	DOIR_TRAP_NONE = 0,
	DOIR_TRAP_ASSERTION = 1,
	DOIR_TRAP_UNDEFINED_OP = 2,
	DOIR_TRAP_SIGNED_OVERFLOW = 3,
	DOIR_TRAP_MEMORY_FAULT = 4,
	DOIR_TRAP_OUT_OF_MEMORY = 5,
	DOIR_TRAP_TIMEOUT = 6,
	DOIR_TRAP_EXIT_CALLED = 7,
	DOIR_TRAP_HOOK_FAILED = 8,
	DOIR_TRAP_HOOK_PENDING = 9,
	DOIR_TRAP_INVALID_CALL = 10
} doir_trap_code_t;

typedef struct doir_trap {
	doir_trap_code_t code;
	const char* message;
	size_t message_len;
} doir_trap_t;

typedef enum doir_value_kind {
	DOIR_VAL_VOID = 0,
	DOIR_VAL_U1 = 1,
	DOIR_VAL_U8 = 2,
	DOIR_VAL_U16 = 3,
	DOIR_VAL_U32 = 4,
	DOIR_VAL_U64 = 5,
	DOIR_VAL_I8 = 6,
	DOIR_VAL_I16 = 7,
	DOIR_VAL_I32 = 8,
	DOIR_VAL_I64 = 9,
	DOIR_VAL_F32 = 10,
	DOIR_VAL_F64 = 11,
	DOIR_VAL_PTR = 12
} doir_value_kind_t;

typedef struct doir_value {
	doir_value_kind_t kind;
	union {
		uint8_t u1;
		uint8_t u8;
		uint16_t u16;
		uint32_t u32;
		uint64_t u64;
		int8_t i8;
		int16_t i16;
		int32_t i32;
		int64_t i64;
		float f32;
		double f64;
		void* ptr;
		uint64_t raw;
	} as;
} doir_value_t;

/* Bitmask controlling which `std.os.*` families are permitted for embedded scripts. */
typedef enum doir_os_policy {
	DOIR_OS_DENY_ALL      = 0u,
	DOIR_OS_ALLOW_HEAP    = 1u << 0,
	DOIR_OS_ALLOW_TIME    = 1u << 1,
	DOIR_OS_ALLOW_FILES   = 1u << 2,
	DOIR_OS_ALLOW_DIRS    = 1u << 3,
	DOIR_OS_ALLOW_PROCESS = 1u << 4,
	DOIR_OS_ALLOW_MEMORY  = 1u << 5,
	DOIR_OS_ALLOW_THREADS = 1u << 6,
	DOIR_OS_SANDBOXED     = (1u << 0) | (1u << 1),
	DOIR_OS_LIVE          = 0x7Fu
} doir_os_policy_t;

typedef enum doir_diag_severity {
	DOIR_DIAG_ERROR = 0,
	DOIR_DIAG_WARNING = 1,
	DOIR_DIAG_INFO = 2
} doir_diag_severity_t;

typedef struct doir_diagnostic {
	doir_diag_severity_t severity;
	const char* message;
	size_t message_len;
	const char* hint;
	size_t hint_len;
	const char* file;
	size_t file_len;
	size_t line;
	size_t column;
} doir_diagnostic_t;

/* --- value constructor helpers ------------------------------------------- */

static inline doir_value_t doir_val_void(void) {
	doir_value_t v;
	v.kind = DOIR_VAL_VOID;
	v.as.raw = 0;
	return v;
}

static inline doir_value_t doir_val_u1(bool x) {
	doir_value_t v;
	v.kind = DOIR_VAL_U1;
	v.as.raw = 0;
	v.as.u1 = x ? 1u : 0u;
	return v;
}

static inline doir_value_t doir_val_u8(uint8_t x) {
	doir_value_t v;
	v.kind = DOIR_VAL_U8;
	v.as.raw = 0;
	v.as.u8 = x;
	return v;
}

static inline doir_value_t doir_val_u16(uint16_t x) {
	doir_value_t v;
	v.kind = DOIR_VAL_U16;
	v.as.raw = 0;
	v.as.u16 = x;
	return v;
}

static inline doir_value_t doir_val_u32(uint32_t x) {
	doir_value_t v;
	v.kind = DOIR_VAL_U32;
	v.as.raw = 0;
	v.as.u32 = x;
	return v;
}

static inline doir_value_t doir_val_u64(uint64_t x) {
	doir_value_t v;
	v.kind = DOIR_VAL_U64;
	v.as.u64 = x;
	return v;
}

static inline doir_value_t doir_val_i8(int8_t x) {
	doir_value_t v;
	v.kind = DOIR_VAL_I8;
	v.as.raw = 0;
	v.as.i8 = x;
	return v;
}

static inline doir_value_t doir_val_i16(int16_t x) {
	doir_value_t v;
	v.kind = DOIR_VAL_I16;
	v.as.raw = 0;
	v.as.i16 = x;
	return v;
}

static inline doir_value_t doir_val_i32(int32_t x) {
	doir_value_t v;
	v.kind = DOIR_VAL_I32;
	v.as.raw = 0;
	v.as.i32 = x;
	return v;
}

static inline doir_value_t doir_val_i64(int64_t x) {
	doir_value_t v;
	v.kind = DOIR_VAL_I64;
	v.as.i64 = x;
	return v;
}

static inline doir_value_t doir_val_f32(float x) {
	doir_value_t v;
	v.kind = DOIR_VAL_F32;
	v.as.raw = 0;
	v.as.f32 = x;
	return v;
}

static inline doir_value_t doir_val_f64(double x) {
	doir_value_t v;
	v.kind = DOIR_VAL_F64;
	v.as.f64 = x;
	return v;
}

static inline doir_value_t doir_val_ptr(void* p) {
	doir_value_t v;
	v.kind = DOIR_VAL_PTR;
	v.as.raw = 0;
	v.as.ptr = p;
	return v;
}

/* --- VFS and host callback signatures ------------------------------------ */

typedef void (*doir_release_file_fn)(void* userdata, const char* data, size_t len);

/*
 * Virtual filesystem file-reader callback. Return true and populate
 * `*out_data` / `*out_len` (plus optional `*out_release`, or NULL if static)
 * when `path` exists; return false otherwise.
 */
typedef bool (*doir_read_file_fn)(
	void* userdata,
	const char* path,
	size_t path_len,
	const char** out_data,
	size_t* out_len,
	doir_release_file_fn* out_release
);

/*
 * Generic stateful C callback registered via `doir_register_host_fn`.
 * Return `DOIR_OK` on success (writing `*out_result` if non-void), or a
 * non-OK status (optionally setting `*out_error_msg` / `*out_error_len`) to
 * raise a clean trap back into DOIR.
 */
typedef doir_status_t (*doir_host_fn_t)(
	void* userdata,
	const doir_value_t* args,
	size_t argc,
	doir_value_t* out_result,
	const char** out_error_msg,
	size_t* out_error_len
);

/* --- creation options ---------------------------------------------------- */

typedef struct doir_options {
	size_t struct_size;
	/* Directory containing `reference/compiler.doir`, `std/standard.doir`, `std/standard.os.doir`. */
	const char* prelude_dir;
	/* Directory containing `reference/backends.comptime_x64.doir` (defaults to `prelude_dir`). */
	const char* backend_dir;
	/* Optional in-memory prelude source overrides (zero embedded sources in libdoir_core). */
	const char* compiler_source;
	size_t compiler_source_len;
	const char* std_source;
	size_t std_source_len;
	const char* std_os_source;
	size_t std_os_source_len;
	/* Optional precompiled `.bin.doir` buffers for warm zero-parse startup. */
	const uint8_t* std_bin_bytes;
	size_t std_bin_len;
	const uint8_t* backend_bin_bytes;
	size_t backend_bin_len;
	/* Optional VFS file reader used for prelude, backend, `paste_file`, and `std.import`. */
	doir_read_file_fn read_file;
	void* read_file_userdata;
	/* Cooperative wall-clock execution timeout in nanoseconds (0 = disabled). */
	uint64_t timeout_ns;
	/* Bitmask of `doir_os_policy_t` flags; ignored unless `os_policy_set` is true (default: DOIR_OS_SANDBOXED). */
	uint32_t os_policy;
	bool os_policy_set;
	/* When true, `doir_core_jit_create` falls back to Mizu JIT on platforms without Core JIT support. */
	bool allow_mizu_fallback;
	/* When true, drops `LoweredFrom` provenance and detached IR immediately after JIT encoding. */
	bool disable_lowering_provenance;
} doir_options_t;

/* --- constructors and lifecycle ------------------------------------------ */

DOIR_API void doir_options_init(doir_options_t* opts);
DOIR_API bool doir_core_jit_supported(void);

DOIR_API doir_status_t doir_mizu_jit_create(const doir_options_t* opts, doir_context_t** out_ctx);
DOIR_API doir_status_t doir_core_jit_create(const doir_options_t* opts, doir_context_t** out_ctx);
DOIR_API void doir_context_destroy(doir_context_t* ctx);

DOIR_API doir_jit_tier_t doir_context_tier(const doir_context_t* ctx);
DOIR_API const char* doir_context_backend_name(const doir_context_t* ctx);

/* --- host C callbacks (DOIR -> C) ---------------------------------------- */

DOIR_API doir_status_t doir_register_host_fn(
	doir_context_t* ctx,
	const char* name,
	doir_host_fn_t fn,
	void* userdata
);

DOIR_API doir_status_t doir_register_native_fn(
	doir_context_t* ctx,
	const char* name,
	void* fn_ptr
);

/* --- loading and compilation (L-Embed) ----------------------------------- */

DOIR_API doir_status_t doir_load_source(
	doir_context_t* ctx,
	const char* virtual_path,
	const char* source,
	size_t source_len
);

DOIR_API doir_status_t doir_load_file(doir_context_t* ctx, const char* path);
DOIR_API doir_status_t doir_compile_all(doir_context_t* ctx);
DOIR_API doir_status_t doir_compile_function(doir_context_t* ctx, const char* name);
DOIR_API bool doir_has_function(const doir_context_t* ctx, const char* name);

/* --- execution (C -> DOIR) ----------------------------------------------- */

DOIR_API doir_status_t doir_run_program(doir_context_t* ctx, doir_value_t* out_result);

DOIR_API doir_status_t doir_call(
	doir_context_t* ctx,
	const char* name,
	const doir_value_t* args,
	size_t argc,
	doir_value_t* out_result
);

DOIR_API doir_status_t doir_call_raw(
	doir_context_t* ctx,
	const char* name,
	const uint64_t* raw_args,
	size_t argc,
	uint64_t* out_raw_result
);

/*
 * Returns a trap-safe, directly callable C function pointer matching `name`'s
 * DOIR prototype (compiling lazily if needed).
 *   - Mizu JIT: libffi closure on native OSes; NULL on wasm32-wasi.
 *   - Core JIT / Full JIT: trap-safe W^X RX native entry point.
 * On trap, records `doir_last_trap(ctx)` and returns zeroed bytes.
 */
DOIR_API void* doir_address_of(doir_context_t* ctx, const char* name);

/* --- runtime controls, traps, and diagnostics ---------------------------- */

DOIR_API doir_status_t doir_set_timeout_ns(doir_context_t* ctx, uint64_t timeout_ns);
DOIR_API doir_status_t doir_set_os_policy(doir_context_t* ctx, uint32_t os_policy);

DOIR_API doir_trap_t doir_last_trap(const doir_context_t* ctx);
DOIR_API void doir_clear_trap(doir_context_t* ctx);

DOIR_API size_t doir_diagnostic_count(const doir_context_t* ctx);
DOIR_API doir_status_t doir_diagnostic_at(
	const doir_context_t* ctx,
	size_t index,
	doir_diagnostic_t* out_diag
);

/* Returns a newly allocated Ariadne-formatted diagnostic report (free with `doir_free_string`). */
DOIR_API char* doir_diagnostics_text(const doir_context_t* ctx, bool color);
DOIR_API void doir_free_string(char* str);

/* --- warm `.bin.doir` snapshot export ------------------------------------ */

DOIR_API doir_status_t doir_export_std_bin(
	doir_context_t* ctx,
	uint8_t** out_bytes,
	size_t* out_len
);

DOIR_API doir_status_t doir_export_backend_bin(
	doir_context_t* ctx,
	uint8_t** out_bytes,
	size_t* out_len
);

DOIR_API void doir_free_bytes(uint8_t* bytes);

/* --- programmatic IR builder (`IR-Build`, `IR-Clone`, `CFG-Edge`) -------- */

typedef uint32_t doir_entity_t;
#define DOIR_INVALID_ENTITY ((doir_entity_t) 0u)

DOIR_API doir_entity_t doir_builder_root(doir_context_t* ctx);
DOIR_API doir_entity_t doir_builder_lookup(doir_context_t* ctx, const char* path);
DOIR_API doir_status_t doir_builder_finish(doir_context_t* ctx);

DOIR_API doir_entity_t doir_builder_create_block(
	doir_context_t* ctx,
	doir_entity_t parent,
	doir_entity_t insert_before,
	const char* name
);
DOIR_API doir_entity_t doir_builder_create_namespace(
	doir_context_t* ctx,
	doir_entity_t parent,
	doir_entity_t insert_before,
	const char* name
);
DOIR_API doir_entity_t doir_builder_create_type(
	doir_context_t* ctx,
	doir_entity_t parent,
	doir_entity_t insert_before,
	const char* name
);
DOIR_API doir_entity_t doir_builder_create_function_type(
	doir_context_t* ctx,
	doir_entity_t parent,
	doir_entity_t insert_before,
	const char* name,
	doir_entity_t return_type
);
DOIR_API doir_entity_t doir_builder_create_parameter(
	doir_context_t* ctx,
	doir_entity_t function_type,
	const char* name,
	doir_entity_t parameter_type
);
DOIR_API doir_entity_t doir_builder_create_function(
	doir_context_t* ctx,
	doir_entity_t parent,
	doir_entity_t insert_before,
	const char* name,
	doir_entity_t function_type
);
DOIR_API doir_entity_t doir_builder_create_valueless(
	doir_context_t* ctx,
	doir_entity_t parent,
	doir_entity_t insert_before,
	const char* name,
	doir_entity_t declaration_type
);
DOIR_API doir_entity_t doir_builder_create_alias(
	doir_context_t* ctx,
	doir_entity_t parent,
	doir_entity_t insert_before,
	const char* name,
	doir_entity_t target
);
DOIR_API doir_entity_t doir_builder_create_integer_constant(
	doir_context_t* ctx,
	doir_entity_t block,
	doir_entity_t insert_before,
	doir_entity_t type_entity,
	uint64_t bits
);
DOIR_API doir_entity_t doir_builder_create_float_constant(
	doir_context_t* ctx,
	doir_entity_t block,
	doir_entity_t insert_before,
	doir_entity_t type_entity,
	uint64_t bits
);
DOIR_API doir_entity_t doir_builder_create_byte_constant(
	doir_context_t* ctx,
	doir_entity_t block,
	doir_entity_t insert_before,
	doir_entity_t type_entity,
	const char* data,
	size_t length
);
DOIR_API doir_entity_t doir_builder_create_call(
	doir_context_t* ctx,
	doir_entity_t block,
	doir_entity_t insert_before,
	doir_entity_t result_type,
	doir_entity_t callee
);
DOIR_API doir_entity_t doir_builder_append_argument(
	doir_context_t* ctx,
	doir_entity_t call,
	doir_entity_t argument
);
DOIR_API doir_entity_t doir_builder_statement_at(
	const doir_context_t* ctx,
	doir_entity_t block,
	size_t index
);
DOIR_API doir_entity_t doir_builder_argument_at(
	const doir_context_t* ctx,
	doir_entity_t call,
	size_t index
);
DOIR_API doir_entity_t doir_builder_parameter_at(
	const doir_context_t* ctx,
	doir_entity_t function_type,
	size_t index
);
DOIR_API doir_entity_t doir_builder_clone_block(
	doir_context_t* ctx,
	doir_entity_t source_block,
	doir_entity_t target_parent,
	doir_entity_t insert_before
);
DOIR_API doir_entity_t doir_builder_replace_callee(
	doir_context_t* ctx,
	doir_entity_t call,
	doir_entity_t new_callee
);
DOIR_API doir_entity_t doir_builder_replace_argument(
	doir_context_t* ctx,
	doir_entity_t call,
	size_t index,
	doir_entity_t new_argument
);
DOIR_API size_t doir_builder_replace_uses(
	doir_context_t* ctx,
	doir_entity_t old_entity,
	doir_entity_t new_entity
);
DOIR_API bool doir_builder_move_statement(
	doir_context_t* ctx,
	doir_entity_t statement,
	doir_entity_t target_block,
	doir_entity_t insert_before
);
DOIR_API bool doir_builder_remove_statement(
	doir_context_t* ctx,
	doir_entity_t block,
	doir_entity_t statement
);
DOIR_API doir_entity_t doir_builder_apply_flag(
	doir_context_t* ctx,
	doir_entity_t target,
	uint64_t flag_bit
);
DOIR_API doir_entity_t doir_builder_set_source_location(
	doir_context_t* ctx,
	doir_entity_t target,
	const char* file,
	size_t byte_start,
	size_t byte_end
);
DOIR_API doir_entity_t doir_builder_add_extra_successor(
	doir_context_t* ctx,
	doir_entity_t statement,
	doir_entity_t target_label
);
DOIR_API doir_entity_t doir_builder_extra_successor_at(
	const doir_context_t* ctx,
	doir_entity_t statement,
	size_t index
);
DOIR_API size_t doir_builder_use_count(
	doir_context_t* ctx,
	doir_entity_t target
);
DOIR_API doir_entity_t doir_builder_use_at(
	doir_context_t* ctx,
	doir_entity_t target,
	size_t index
);
DOIR_API doir_entity_t doir_builder_report_diagnostic(
	doir_context_t* ctx,
	uint8_t severity,
	const char* message,
	const char* help,
	doir_entity_t target
);
DOIR_API bool doir_builder_verify(
	doir_context_t* ctx,
	doir_entity_t scope_entity
);

#ifdef __cplusplus
}
#endif

#endif /* DOIR_CORE_H */
