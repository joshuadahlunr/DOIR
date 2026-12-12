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

#ifdef __cplusplus
}
#endif

#endif /* DOIR_H */
