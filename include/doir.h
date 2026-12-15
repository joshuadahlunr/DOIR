/*
 * DOIR Full JIT C99 Embedding ABI (`libdoir`, `roadmap.md` Phase 13).
 *
 * Extends `<doir_core.h>` with the **Full JIT** tier (`doir_full_jit_create`),
 * powered by the full `P-Full` query-driven DOIR compiler (custom towers,
 * `compiler.levels.*`, `bind_pass`, `compiler.jit_backend(level)`, on-disk
 * `--module-root` `.bin.doir` cache, and incremental re-JIT via
 * `doir_reload_source` / `doir_edit_source`).
 *
 * Every context returned by `doir_full_jit_create` is a standard
 * `doir_context_t*` usable with all `<doir_core.h>` APIs (`doir_load_source`,
 * `doir_compile_all`, `doir_compile_function`, `doir_call`, `doir_call_raw`,
 * `doir_address_of`, `doir_register_host_fn`, `doir_register_native_fn`,
 * `doir_set_timeout_ns`, `doir_set_os_policy`, `doir_last_trap`,
 * `doir_diagnostics_text`, `doir_context_destroy`).
 */
#ifndef DOIR_H
#define DOIR_H

#include "doir_core.h"

#ifdef __cplusplus
extern "C" {
#endif

typedef enum doir_comptime_host {
	DOIR_COMPTIME_AUTO = 0,
	DOIR_COMPTIME_JIT = 1,
	DOIR_COMPTIME_MIZU = 2
} doir_comptime_host_t;

typedef struct doir_full_options {
	doir_options_t core;
	/* Optional `--module-root` directory for mirrored `.bin.doir` module & backend caching. */
	const char* module_root;
	/* Comptime execution host selection (`auto`, `jit`, `mizu`). */
	doir_comptime_host_t comptime_host;
} doir_full_options_t;

DOIR_API void doir_full_options_init(doir_full_options_t* opts);

DOIR_API doir_status_t doir_full_jit_create(
	const doir_full_options_t* opts,
	doir_context_t** out_ctx
);

/*
 * Incrementally replaces the source of `virtual_path` through DOIR's query
 * engine (`doir.source.commitFile`), bumps the revision, preserves unchanged
 * memos via early cutoff, and invalidates only affected JIT slots.
 */
DOIR_API doir_status_t doir_reload_source(
	doir_context_t* ctx,
	const char* virtual_path,
	const char* new_source,
	size_t new_source_len
);

/*
 * Applies a byte-range incremental edit to `virtual_path` through
 * `doir.source.commitEdit`, reusing unchanged declarations and re-JITing
 * only functions invalidated by the edit.
 */
DOIR_API doir_status_t doir_edit_source(
	doir_context_t* ctx,
	const char* virtual_path,
	size_t byte_start,
	size_t byte_end,
	const char* replacement,
	size_t replacement_len
);

/* Returns the current query engine revision (0 for non-Full-JIT contexts). */
DOIR_API uint64_t doir_full_revision(const doir_context_t* ctx);

/* --- pluggable native host frontends (`I-Language`) ---------------------- */

/*
 * Native host frontend callback registered via `doir_register_frontend`.
 * Parses `source[0 .. source_len]` and emits declarations into `target_block`
 * before `insert_before` via `doir_builder_*` / `doir_builder_create_lookup_*`.
 * Return `DOIR_OK` on success, or an error status on failure.
 */
typedef doir_status_t (*doir_frontend_fn_t)(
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
);

DOIR_API doir_status_t doir_register_frontend(
	doir_context_t* ctx,
	const char* language_name,
	doir_frontend_fn_t callback,
	void* userdata
);

DOIR_API doir_status_t doir_register_frontend_extension(
	doir_context_t* ctx,
	const char* extension,
	const char* language_name
);

/* Pre-resolution AST constructors for native `I-Language` frontends (`IR-Build`). */
DOIR_API doir_entity_t doir_builder_create_lookup_call(
	doir_context_t* ctx,
	doir_entity_t block,
	doir_entity_t insert_before,
	const char* name,
	const char* type_path,
	const char* callee_path
);
DOIR_API doir_entity_t doir_builder_append_lookup_argument(
	doir_context_t* ctx,
	doir_entity_t call,
	const char* argument_path
);
DOIR_API doir_entity_t doir_builder_create_lookup_reference(
	doir_context_t* ctx,
	doir_entity_t block,
	doir_entity_t insert_before,
	const char* name,
	const char* type_path,
	const char* value_path
);
DOIR_API doir_entity_t doir_builder_create_lookup_literal(
	doir_context_t* ctx,
	doir_entity_t block,
	doir_entity_t insert_before,
	const char* name,
	const char* type_path,
	const char* literal_text
);
DOIR_API doir_entity_t doir_builder_create_lookup_block(
	doir_context_t* ctx,
	doir_entity_t block,
	doir_entity_t insert_before,
	const char* name,
	const char* type_path
);
DOIR_API doir_entity_t doir_builder_create_lookup_valueless(
	doir_context_t* ctx,
	doir_entity_t block,
	doir_entity_t insert_before,
	const char* name,
	const char* type_path
);
DOIR_API doir_entity_t doir_builder_create_lookup_function_type(
	doir_context_t* ctx,
	doir_entity_t parent,
	doir_entity_t insert_before,
	const char* name,
	const char* return_type_path
);
DOIR_API doir_entity_t doir_builder_create_lookup_parameter(
	doir_context_t* ctx,
	doir_entity_t function_type,
	const char* name,
	const char* type_path,
	const char* default_text
);
DOIR_API doir_entity_t doir_builder_set_type_entity(
	doir_context_t* ctx,
	doir_entity_t target,
	doir_entity_t type_entity
);

#ifdef __cplusplus
}
#endif

#endif /* DOIR_H */
