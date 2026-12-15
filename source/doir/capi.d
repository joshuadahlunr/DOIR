/// C99 **Full JIT** embedding ABI (`libdoir`, matching `include/doir.h`, `roadmap.md` Phase 13).
/// Extends `doir.core.capi` (`<doir_core.h>`) with `doir_full_jit_create`, backed by the full `P-Full` query compiler (`doir.query`, `doir.build`, `doir.source`, `doir.tower`, `doir.passes`, and `--module-root` `.bin.doir` caches).
/// Supports custom compiler towers, `bind_pass` rewrites/checks, `compiler.jit_backend(level)`, and selective incremental re-JIT via `doir_reload_source` and `doir_edit_source`.
///
/// Examples:
/// ---
/// static import doir.core.capi;
/// DoirFullOptions opts;
/// doir_full_options_init(&opts);
/// assert(opts.core.struct_size == doir.core.capi.DoirOptions.sizeof);
/// assert(opts.comptime_host == DoirComptimeHost.DOIR_COMPTIME_AUTO);
/// ---
module doir.capi;

static import diagnose;
static import diagnose.render;
static import doir.build;
static import doir.components.query;
static import doir.comptime;
static import doir.core.capi;
static import doir.core.components.ast;
static import doir.core.diagnostics;
static import doir.core.evaluation;
static import doir.core.ir_builder;
static import doir.core.jit;
static import doir.core.jit_native;
static import doir.core.lowering;
static import doir.core.modules;
static import doir.core.paste;
static import doir.core.std.os;
static import doir.core.strings;
static import doir.frontend;
static import doir.module_cache;
static import doir.parser;
static import doir.query;
static import doir.semantics;
static import doir.source;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.io;
static import fp.pointer;
static import fp.rope;
static import fp.string;
static import std.typecons;

@nogc nothrow:


// --- C99 Full JIT ABI enums and structs (matching `include/doir.h`) ----------

/// Comptime execution host selection matching `doir_comptime_host_t`.
enum DoirComptimeHost : int {
	DOIR_COMPTIME_AUTO = 0, /// Native DOIR-backend x86-64 JIT when supported, otherwise baked-in Mizu.
	DOIR_COMPTIME_JIT = 1, /// Native DOIR-backend x86-64 JIT.
	DOIR_COMPTIME_MIZU = 2, /// Baked-in portable Mizu VM.
}

/// Full JIT creation options matching `doir_full_options_t`.
extern(C) struct DoirFullOptions {
	doir.core.capi.DoirOptions core; /// Base `<doir_core.h>` options.
	const(char)* module_root = null; /// Optional `--module-root` directory for `.bin.doir` caches.
	int comptime_host = DoirComptimeHost.DOIR_COMPTIME_AUTO; /// Comptime/runtime host policy (`DoirComptimeHost`).
}


// --- exported C99 entry points (`include/doir.h`) ----------------------------

/// Initializes `opts` to safe defaults (`core.struct_size`, `DOIR_OS_SANDBOXED`, `DOIR_COMPTIME_AUTO`).
///
/// Params:
///   opts = Options struct to initialize.
///
/// Examples:
/// ---
/// DoirFullOptions opts;
/// doir_full_options_init(&opts);
/// assert(opts.comptime_host == DoirComptimeHost.DOIR_COMPTIME_AUTO);
/// ---
export extern(C) void doir_full_options_init(DoirFullOptions* opts) @trusted {
	if (opts is null) return;
	*opts = DoirFullOptions.init;
	doir.core.capi.doir_options_init(&opts.core);
	opts.comptime_host = DoirComptimeHost.DOIR_COMPTIME_AUTO;
}

/// Creates a **Full JIT** embedding context returning a unified `DoirContext*` usable with all `<doir_core.h>` and `<doir.h>` APIs.
///
/// Params:
///   opts = Full JIT creation options.
///   out_context = Receives the created `DoirContext*` on `DOIR_OK`.
///
/// Returns: `DoirStatus` result code.
///
/// Examples:
/// ---
/// static import doir.core.capi;
/// doir.core.capi.DoirContext* context;
/// context = null;
/// assert(doir_full_jit_create(null, &context) == doir.core.capi.DoirStatus.DOIR_ERR_INVALID_ARG);
/// ---
export extern(C) int doir_full_jit_create(const(DoirFullOptions)* opts, doir.core.capi.DoirContext** out_context) @trusted {
	if (out_context is null) return doir.core.capi.DoirStatus.DOIR_ERR_INVALID_ARG;
	*out_context = null;
	if (opts is null) return doir.core.capi.DoirStatus.DOIR_ERR_INVALID_ARG;
	if (opts.core.struct_size != 0 && opts.core.struct_size != doir.core.capi.DoirOptions.sizeof)
		return doir.core.capi.DoirStatus.DOIR_ERR_INVALID_ARG;

	auto context = cast(FullContext*) fp.pointer.allocator(null, FullContext.sizeof);
	if (context is null) return doir.core.capi.DoirStatus.DOIR_ERR_OOM;
	*context = FullContext.init;
	context.header.ops = &fullContextOps;
	context.comptimeHost = mapComptimeHost(opts.comptime_host);
	context.osPolicy = opts.core.os_policy_set ? opts.core.os_policy : doir.core.capi.DoirOsPolicy.DOIR_OS_SANDBOXED;
	context.osTable = doir.core.std.os.sandboxedOsTable(context.osPolicy);
	context.timeoutNs = opts.core.timeout_ns;
	context.disableLoweringProvenance = opts.core.disable_lowering_provenance;
	context.readFileFn = opts.core.read_file;
	context.readFileUserdata = cast(void*) opts.core.read_file_userdata;

	immutable status = initFullBase(*context, *opts);
	if (status != doir.core.capi.DoirStatus.DOIR_OK) {
		fullDestroy(&context.header);
		return status;
	}
	*out_context = &context.header;
	return doir.core.capi.DoirStatus.DOIR_OK;
}

/// Incrementally replaces the source of `virtual_path`, advancing `doir_full_revision`, preserving unchanged memos via early cutoff, and invalidating only affected JIT slots.
///
/// Params:
///   context = Full JIT context.
///   virtual_path = NUL-terminated path of the previously loaded document.
///   new_source = Replacement UTF-8 source pointer.
///   new_source_len = Byte length of `new_source` (0 measures via NUL terminator).
///
/// Returns: `DoirStatus` result code.
///
/// Examples:
/// ---
/// static import doir.core.capi;
/// assert(doir_reload_source(null, "a.doir", null, 0) == doir.core.capi.DoirStatus.DOIR_ERR_INVALID_ARG);
/// ---
export extern(C) int doir_reload_source(doir.core.capi.DoirContext* context, const(char)* virtual_path, const(char)* new_source, size_t new_source_len) @trusted {
	if (context is null || context.ops !is &fullContextOps || new_source is null)
		return doir.core.capi.DoirStatus.DOIR_ERR_INVALID_ARG;
	immutable hasPath = virtual_path !is null && virtual_path[0] != '\0';
	const pathSlice = hasPath ? fp.string.slice(virtual_path) : "<memory>";
	const textSlice = new_source_len != 0 ? new_source[0 .. new_source_len] : fp.string.slice(new_source);
	return fullReloadSource(*cast(FullContext*) context, pathSlice, textSlice);
}

/// Applies an incremental byte-range edit `[byte_start, byte_end)` to `virtual_path` through `doir.source.commitEdit`, reusing unchanged declarations and re-JITing only affected functions.
///
/// Params:
///   context = Full JIT context.
///   virtual_path = NUL-terminated path of the loaded document.
///   byte_start = Inclusive UTF-8 start byte offset.
///   byte_end = Exclusive UTF-8 end byte offset.
///   replacement = Replacement UTF-8 slice pointer (may be null when `replacement_len == 0`).
///   replacement_len = Byte length of `replacement`.
///
/// Returns: `DoirStatus` result code.
///
/// Examples:
/// ---
/// static import doir.core.capi;
/// assert(doir_edit_source(null, "a.doir", 0, 0, null, 0) == doir.core.capi.DoirStatus.DOIR_ERR_INVALID_ARG);
/// ---
export extern(C) int doir_edit_source(doir.core.capi.DoirContext* context, const(char)* virtual_path, size_t byte_start, size_t byte_end, const(char)* replacement, size_t replacement_len) @trusted {
	if (context is null || context.ops !is &fullContextOps || byte_end < byte_start)
		return doir.core.capi.DoirStatus.DOIR_ERR_INVALID_ARG;
	if (replacement_len != 0 && replacement is null) return doir.core.capi.DoirStatus.DOIR_ERR_INVALID_ARG;
	immutable hasPath = virtual_path !is null && virtual_path[0] != '\0';
	const pathSlice = hasPath ? fp.string.slice(virtual_path) : "<memory>";
	const replSlice = replacement_len == 0 ? null : replacement[0 .. replacement_len];
	return fullEditSource(*cast(FullContext*) context, pathSlice, byte_start, byte_end, replSlice);
}

/// Returns the current query revision of Full JIT `context`, or `0` for non-Full-JIT contexts.
///
/// Params:
///   context = Active context.
///
/// Returns: Monotonically increasing revision number, or `0`.
///
/// Examples:
/// ---
/// assert(doir_full_revision(null) == 0);
/// ---
export extern(C) ulong doir_full_revision(const(doir.core.capi.DoirContext)* context) @trusted {
	if (context is null || context.ops !is &fullContextOps) return 0;
	const full = cast(const(FullContext)*) context;
	return full.engine.revision + full.customRevision;
}


/// Native host frontend callback signature matching `doir_frontend_fn_t` (`I-Language`).
alias DoirFrontendFn = extern(C) int function(void* userdata, doir.core.capi.DoirContext* context, const(char)* source, size_t source_len, const(char)* file_path, uint base_byte_offset, uint base_line, uint base_column, ecrs.registry.EntityId target_block, ecrs.registry.EntityId insert_before) @nogc nothrow;

/// Registers native host frontend `callback` under `language_name` on Full JIT `context` (`I-Language`).
///
/// Params:
///   context = Full JIT context.
///   language_name = NUL-terminated language name (e.g. `"mini_c"`).
///   callback = Native frontend callback emitting declarations into `target_block`.
///   userdata = Opaque user pointer forwarded to `callback`.
///
/// Returns: `DoirStatus` result code.
///
/// Examples:
/// ---
/// static import doir.core.capi;
/// assert(doir_register_frontend(null, "mini", null, null) == doir.core.capi.DoirStatus.DOIR_ERR_INVALID_ARG);
/// ---
export extern(C) int doir_register_frontend(doir.core.capi.DoirContext* context, const(char)* language_name, DoirFrontendFn callback, void* userdata) @trusted {
	if (context is null || context.ops !is &fullContextOps || language_name is null || language_name[0] == '\0' || callback is null)
		return doir.core.capi.DoirStatus.DOIR_ERR_INVALID_ARG;
	auto full = cast(FullContext*) context;
	const langSlice = fp.string.slice(language_name);
	if (!upsertNativeFrontend(*full, langSlice, callback, userdata))
		return doir.core.capi.DoirStatus.DOIR_ERR_OOM;
	if (!doir.frontend.registerNativeFrontend(full.baseBuild.frontends, langSlice, &nativeFrontendTrampoline, findNativeFrontendBinding(*full, langSlice)))
		return doir.core.capi.DoirStatus.DOIR_ERR_OOM;
	return doir.core.capi.DoirStatus.DOIR_OK;
}

/// Maps file `extension` (such as `".minic"`) to registered frontend `language_name` on Full JIT `context` (`I-Language`).
///
/// Params:
///   context = Full JIT context.
///   extension = NUL-terminated file extension (e.g. `".minic"`).
///   language_name = NUL-terminated registered frontend name.
///
/// Returns: `DoirStatus` result code.
///
/// Examples:
/// ---
/// static import doir.core.capi;
/// assert(doir_register_frontend_extension(null, ".minic", "mini_c") == doir.core.capi.DoirStatus.DOIR_ERR_INVALID_ARG);
/// ---
export extern(C) int doir_register_frontend_extension(doir.core.capi.DoirContext* context, const(char)* extension, const(char)* language_name) @trusted {
	if (context is null || context.ops !is &fullContextOps || extension is null || extension[0] == '\0' || language_name is null || language_name[0] == '\0')
		return doir.core.capi.DoirStatus.DOIR_ERR_INVALID_ARG;
	auto full = cast(FullContext*) context;
	const extSlice = fp.string.slice(extension);
	const langSlice = fp.string.slice(language_name);
	if (!upsertNativeExtension(*full, extSlice, langSlice))
		return doir.core.capi.DoirStatus.DOIR_ERR_OOM;
	if (!doir.frontend.registerExtension(full.baseBuild.frontends, extSlice, langSlice, ecrs.registry.invalidEntity))
		return doir.core.capi.DoirStatus.DOIR_ERR_OOM;
	return doir.core.capi.DoirStatus.DOIR_OK;
}

/// Creates a pre-resolution `LookupCall` declaration inside `block` before `insert_before` (`IR-Build`).
///
/// Params:
///   context = Active context.
///   block = Target enclosing block entity.
///   insert_before = Existing sibling entity or `DOIR_INVALID_ENTITY` to append.
///   name = Optional NUL-terminated declaration name.
///   type_path = NUL-terminated declared type path (e.g. `"_"` or `"std.numbers.u64"`).
///   callee_path = NUL-terminated dotted callee path.
///
/// Returns: Created entity id, or `DOIR_INVALID_ENTITY` on failure.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// assert(doir_builder_create_lookup_call(null, 0, 0, "x", "_", "f") == ecrs.registry.invalidEntity);
/// ---
export extern(C) ecrs.registry.EntityId doir_builder_create_lookup_call(doir.core.capi.DoirContext* context, ecrs.registry.EntityId block, ecrs.registry.EntityId insert_before, const(char)* name, const(char)* type_path, const(char)* callee_path) @trusted {
	auto evaluation = evaluationForBuilder(context);
	if (evaluation is null || type_path is null || callee_path is null) return ecrs.registry.invalidEntity;
	return doir.core.ir_builder.createLookupCall(*evaluation, block, block, insert_before, cSliceOrEmpty(name), fp.string.slice(type_path), fp.string.slice(callee_path));
}

/// Appends unresolved dotted argument path `argument_path` onto `call` (`IR-Build`).
///
/// Params:
///   context = Active context.
///   call = Target call entity created by `doir_builder_create_lookup_call`.
///   argument_path = NUL-terminated dotted argument name.
///
/// Returns: `call` on success, or `DOIR_INVALID_ENTITY` on failure.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// assert(doir_builder_append_lookup_argument(null, 0, "x") == ecrs.registry.invalidEntity);
/// ---
export extern(C) ecrs.registry.EntityId doir_builder_append_lookup_argument(doir.core.capi.DoirContext* context, ecrs.registry.EntityId call, const(char)* argument_path) @trusted {
	auto evaluation = evaluationForBuilder(context);
	if (evaluation is null || argument_path is null) return ecrs.registry.invalidEntity;
	return doir.core.ir_builder.appendLookupArgument(*evaluation, call, call, fp.string.slice(argument_path));
}

/// Creates a pre-resolution `LookupValue` reference or alias declaration inside `block` (`IR-Build`).
///
/// Params:
///   context = Active context.
///   block = Target enclosing block entity.
///   insert_before = Existing sibling entity or `DOIR_INVALID_ENTITY` to append.
///   name = Optional NUL-terminated declaration name.
///   type_path = NUL-terminated declared type path.
///   value_path = NUL-terminated dotted value path.
///
/// Returns: Created entity id, or `DOIR_INVALID_ENTITY` on failure.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// assert(doir_builder_create_lookup_reference(null, 0, 0, "x", "_", "y") == ecrs.registry.invalidEntity);
/// ---
export extern(C) ecrs.registry.EntityId doir_builder_create_lookup_reference(doir.core.capi.DoirContext* context, ecrs.registry.EntityId block, ecrs.registry.EntityId insert_before, const(char)* name, const(char)* type_path, const(char)* value_path) @trusted {
	auto evaluation = evaluationForBuilder(context);
	if (evaluation is null || type_path is null || value_path is null) return ecrs.registry.invalidEntity;
	return doir.core.ir_builder.createLookupReference(*evaluation, block, block, insert_before, cSliceOrEmpty(name), fp.string.slice(type_path), fp.string.slice(value_path));
}

/// Creates a pre-resolution typed literal declaration inside `block` (`IR-Build`).
///
/// Params:
///   context = Active context.
///   block = Target enclosing block entity.
///   insert_before = Existing sibling entity or `DOIR_INVALID_ENTITY` to append.
///   name = Optional NUL-terminated declaration name.
///   type_path = NUL-terminated declared type path.
///   literal_text = NUL-terminated DOIR literal spelling (integer, float, string, or char).
///
/// Returns: Created entity id, or `DOIR_INVALID_ENTITY` on failure.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// assert(doir_builder_create_lookup_literal(null, 0, 0, "x", "std.u8", "1") == ecrs.registry.invalidEntity);
/// ---
export extern(C) ecrs.registry.EntityId doir_builder_create_lookup_literal(doir.core.capi.DoirContext* context, ecrs.registry.EntityId block, ecrs.registry.EntityId insert_before, const(char)* name, const(char)* type_path, const(char)* literal_text) @trusted {
	auto evaluation = evaluationForBuilder(context);
	if (evaluation is null || type_path is null || literal_text is null) return ecrs.registry.invalidEntity;
	return doir.core.ir_builder.createLookupLiteral(*evaluation, block, block, insert_before, cSliceOrEmpty(name), fp.string.slice(type_path), fp.string.slice(literal_text));
}

/// Creates a pre-resolution block, namespace, or aggregate declaration inside `block` (`IR-Build`).
///
/// Params:
///   context = Active context.
///   block = Target enclosing block entity.
///   insert_before = Existing sibling entity or `DOIR_INVALID_ENTITY` to append.
///   name = Optional NUL-terminated declaration name.
///   type_path = NUL-terminated declared type path (`"block"`, `"namespace"`, `"type"`, or a function type name).
///
/// Returns: Created block entity id, or `DOIR_INVALID_ENTITY` on failure.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// assert(doir_builder_create_lookup_block(null, 0, 0, "b", "block") == ecrs.registry.invalidEntity);
/// ---
export extern(C) ecrs.registry.EntityId doir_builder_create_lookup_block(doir.core.capi.DoirContext* context, ecrs.registry.EntityId block, ecrs.registry.EntityId insert_before, const(char)* name, const(char)* type_path) @trusted {
	auto evaluation = evaluationForBuilder(context);
	if (evaluation is null || type_path is null) return ecrs.registry.invalidEntity;
	return doir.core.ir_builder.createLookupBlock(*evaluation, block, block, insert_before, cSliceOrEmpty(name), fp.string.slice(type_path));
}

/// Creates a pre-resolution valueless declaration (`name : type_path`) inside `block` (`IR-Build`).
///
/// Params:
///   context = Active context.
///   block = Target enclosing block entity.
///   insert_before = Existing sibling entity or `DOIR_INVALID_ENTITY` to append.
///   name = Optional NUL-terminated declaration name.
///   type_path = NUL-terminated declared type path.
///
/// Returns: Created entity id, or `DOIR_INVALID_ENTITY` on failure.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// assert(doir_builder_create_lookup_valueless(null, 0, 0, "x", "std.u8") == ecrs.registry.invalidEntity);
/// ---
export extern(C) ecrs.registry.EntityId doir_builder_create_lookup_valueless(doir.core.capi.DoirContext* context, ecrs.registry.EntityId block, ecrs.registry.EntityId insert_before, const(char)* name, const(char)* type_path) @trusted {
	auto evaluation = evaluationForBuilder(context);
	if (evaluation is null || type_path is null) return ecrs.registry.invalidEntity;
	return doir.core.ir_builder.createLookupValueless(*evaluation, block, block, insert_before, cSliceOrEmpty(name), fp.string.slice(type_path));
}

/// Creates a pre-resolution `FunctionType` declaration inside `parent` (`IR-Build`).
///
/// Params:
///   context = Active context.
///   parent = Enclosing parent block entity.
///   insert_before = Existing sibling entity or `DOIR_INVALID_ENTITY` to append.
///   name = Optional NUL-terminated type declaration name.
///   return_type_path = Optional NUL-terminated return type path (empty for void).
///
/// Returns: Created function-type entity id, or `DOIR_INVALID_ENTITY` on failure.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// assert(doir_builder_create_lookup_function_type(null, 0, 0, "ft", "std.u8") == ecrs.registry.invalidEntity);
/// ---
export extern(C) ecrs.registry.EntityId doir_builder_create_lookup_function_type(doir.core.capi.DoirContext* context, ecrs.registry.EntityId parent, ecrs.registry.EntityId insert_before, const(char)* name, const(char)* return_type_path) @trusted {
	auto evaluation = evaluationForBuilder(context);
	if (evaluation is null) return ecrs.registry.invalidEntity;
	return doir.core.ir_builder.createLookupFunctionType(*evaluation, parent, parent, insert_before, cSliceOrEmpty(name), cSliceOrEmpty(return_type_path));
}

/// Appends a pre-resolution parameter to `function_type` (`IR-Build`).
///
/// Params:
///   context = Active context.
///   function_type = Function-type entity created by `doir_builder_create_lookup_function_type`.
///   name = Optional NUL-terminated parameter name.
///   type_path = NUL-terminated parameter type path.
///   default_text = Optional NUL-terminated default-value spelling.
///
/// Returns: Created parameter entity id, or `DOIR_INVALID_ENTITY` on failure.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// assert(doir_builder_create_lookup_parameter(null, 0, "x", "std.u8", null) == ecrs.registry.invalidEntity);
/// ---
export extern(C) ecrs.registry.EntityId doir_builder_create_lookup_parameter(doir.core.capi.DoirContext* context, ecrs.registry.EntityId function_type, const(char)* name, const(char)* type_path, const(char)* default_text) @trusted {
	auto evaluation = evaluationForBuilder(context);
	if (evaluation is null || type_path is null) return ecrs.registry.invalidEntity;
	return doir.core.ir_builder.createLookupParameter(*evaluation, function_type, function_type, cSliceOrEmpty(name), fp.string.slice(type_path), cSliceOrEmpty(default_text));
}

/// Attaches resolved or in-place `type_entity` directly as `target`'s declared `TypeOf` (`IR-Build`).
///
/// Params:
///   context = Active context.
///   target = Declaration entity to update.
///   type_entity = Function-type or type entity id.
///
/// Returns: `target` on success, or `DOIR_INVALID_ENTITY` on failure.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// assert(doir_builder_set_type_entity(null, 0, 0) == ecrs.registry.invalidEntity);
/// ---
export extern(C) ecrs.registry.EntityId doir_builder_set_type_entity(doir.core.capi.DoirContext* context, ecrs.registry.EntityId target, ecrs.registry.EntityId type_entity) @trusted {
	auto evaluation = evaluationForBuilder(context);
	if (evaluation is null) return ecrs.registry.invalidEntity;
	return doir.core.ir_builder.setTypeEntity(*evaluation, target, target, type_entity);
}

private doir.core.evaluation.Evaluation* evaluationForBuilder(doir.core.capi.DoirContext* context) @trusted {
	if (context is null || context.ops is null || context.ops.builderEvaluation is null) return null;
	return context.ops.builderEvaluation(context);
}

private const(char)[] cSliceOrEmpty(const(char)* text) @trusted {
	return text is null ? null : fp.string.slice(text);
}

// --- concrete FullContext state and ContextOps vtable ------------------------

private struct NativeFnBinding {
	fp.string.String name;
	void* nativeEntry = null;
}

private struct NativeFrontendBinding {
	fp.string.String name;
	DoirFrontendFn callback = null;
	void* userdata = null;
}

private struct NativeExtensionBinding {
	fp.string.String extension;
	fp.string.String language;
}

private struct FullContext {
	doir.core.capi.DoirContext header;
	ecrs.context.Context store;
	doir.core.strings.Strings strings;
	doir.query.QueryEngine engine;
	doir.build.Build baseBuild;
	doir.core.jit.Jit baseJit;
	doir.core.jit_native.NativeJitContext baseNativeContext;
	ecrs.registry.EntityId baseBackendTarget = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId activeFile = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId activeRoot = ecrs.registry.invalidEntity;
	fp.string.String activePath;
	size_t changeCursor = 0;
	bool baseNativeActive = false;

	bool customMode = false;
	doir.build.Build customBuild;
	doir.core.jit.Jit customJit;
	doir.core.jit_native.NativeJitContext customNativeContext;
	ecrs.registry.EntityId customBackendTarget = ecrs.registry.invalidEntity;
	bool customNativeActive = false;
	fp.string.String customPath;
	fp.string.String customText;
	ulong customRevision = 0;

	fp.string.String preludeDir;
	fp.string.String backendDir;
	fp.string.String moduleRoot;
	fp.dynarray.DynamicArray!ubyte cachedBackendBytes;
	doir.comptime.ComptimeHost comptimeHost = doir.comptime.ComptimeHost.auto_;
	doir.core.std.os.OsTable osTable;
	uint osPolicy = doir.core.capi.DoirOsPolicy.DOIR_OS_SANDBOXED;
	ulong timeoutNs = 0;
	bool disableLoweringProvenance = false;
	doir.core.capi.DoirReadFileFn readFileFn = null;
	void* readFileUserdata = null;

	fp.dynarray.DynamicArray!(doir.core.capi.HostFnBinding*) hostBindings;
	fp.dynarray.DynamicArray!NativeFnBinding nativeBindings;
	fp.dynarray.DynamicArray!(NativeFrontendBinding*) frontendBindings;
	fp.dynarray.DynamicArray!NativeExtensionBinding frontendExtensions;
	fp.dynarray.DynamicArray!(doir.core.capi.CachedDiagnostic) diagnostics;
	fp.string.String lastTrapOwned;
}

private static immutable doir.core.capi.ContextOps fullContextOps = doir.core.capi.ContextOps(
	&fullDestroy,
	&fullTier,
	&fullBackendName,
	&fullRegisterHostFn,
	&fullRegisterNativeFn,
	&fullLoadSource,
	&fullLoadFile,
	&fullCompileAll,
	&fullCompileFunction,
	&fullHasFunction,
	&fullRunProgram,
	&fullCall,
	&fullCallRaw,
	&fullAddressOf,
	&fullSetTimeoutNs,
	&fullSetOsPolicy,
	&fullLastTrap,
	&fullClearTrap,
	&fullDiagnosticCount,
	&fullDiagnosticAt,
	&fullDiagnosticsText,
	&fullExportStdBin,
	&fullExportBackendBin,
	&fullBuilderEvaluation,
	&fullBuilderRoot,
	&fullBuilderFinish,
);


// --- initialization and helpers ----------------------------------------------

private doir.comptime.ComptimeHost mapComptimeHost(int value) {
	if (value == DoirComptimeHost.DOIR_COMPTIME_JIT) return doir.comptime.ComptimeHost.jit;
	if (value == DoirComptimeHost.DOIR_COMPTIME_MIZU) return doir.comptime.ComptimeHost.mizu;
	return doir.comptime.ComptimeHost.auto_;
}

private fp.string.String copyDirWithSlash(const(char)* raw) @trusted {
	if (raw is null || raw[0] == '\0') return fp.string.String.init;
	const slice = fp.string.slice(raw);
	immutable needSlash = slice[$ - 1] != '/' && slice[$ - 1] != '\\';
	return needSlash
		? fp.string.joined(slice, "/").get(fp.string.String.init)
		: fp.string.clone(slice).get(fp.string.String.init);
}

private std.typecons.Nullable!(fp.string.String) fullReadFileHook(void* rawContext, const(char)[] path) @trusted {
	auto context = cast(FullContext*) rawContext;
	if (context is null) return typeof(return).init;
	if (context.readFileFn !is null) {
		const(char)* data = null;
		size_t length = 0;
		doir.core.capi.DoirReleaseFileFn release = null;
		if (context.readFileFn(context.readFileUserdata, path.ptr, path.length, &data, &length, &release)) {
			auto cloned = length == 0 ? fp.string.clone("") : (data !is null ? fp.string.clone(data[0 .. length]) : typeof(fp.string.clone("")).init);
			if (release !is null) release(context.readFileUserdata, data, length);
			return cloned;
		}
	}
	return fp.io.readFile(path);
}

private doir.build.Prelude preludeOf(ref const FullContext context) {
	return doir.build.Prelude(fp.string.slice(context.preludeDir), fp.string.slice(context.moduleRoot));
}

private int initFullBase(ref FullContext context, ref const DoirFullOptions opts) @trusted {
	context.preludeDir = copyDirWithSlash(opts.core.prelude_dir);
	context.backendDir = copyDirWithSlash(opts.core.backend_dir);
	if (opts.module_root !is null && opts.module_root[0] != '\0') {
		const cloned = fp.string.clone(fp.string.slice(opts.module_root));
		if (cloned.isNull) return doir.core.capi.DoirStatus.DOIR_ERR_OOM;
		context.moduleRoot = cast(fp.string.String) cloned.get;
	}
	if (opts.core.backend_bin_bytes !is null && opts.core.backend_bin_len != 0) {
		if (!fp.dynarray.concatenate(context.cachedBackendBytes, opts.core.backend_bin_bytes[0 .. opts.core.backend_bin_len]))
			return doir.core.capi.DoirStatus.DOIR_ERR_OOM;
	}

	context.store = ecrs.context.create();
	doir.query.initialize(context.engine, context.store);
	context.engine.strings = &context.strings;
	if (!doir.build.openSharedBase(context.baseBuild, context.engine, context.strings, preludeOf(context)))
		return doir.core.capi.DoirStatus.DOIR_ERR_OOM;
	if (context.baseBuild.unreadable) return doir.core.capi.DoirStatus.DOIR_ERR_IO;
	if (context.baseBuild.tower.failed) return doir.core.capi.DoirStatus.DOIR_ERR_SEMANTIC;
	configureBuildRuntime(context, context.baseBuild);
	context.changeCursor = doir.query.changesSince(context.engine, 0).next;
	return initJitOnBuild(context, context.baseBuild, context.baseJit, context.baseNativeContext, context.baseBackendTarget, context.baseNativeActive);
}

private int nativeFrontendTrampoline(void* userData, void* hostContext, const(char)* source, size_t sourceLen, const(char)* filePath, uint baseByteOffset, uint baseLine, uint baseColumn, ecrs.registry.EntityId targetBlock, ecrs.registry.EntityId insertBefore) @trusted {
	auto binding = cast(NativeFrontendBinding*) userData;
	if (binding is null || binding.callback is null) return doir.core.capi.DoirStatus.DOIR_ERR_INVALID_ARG;
	return binding.callback(binding.userdata, cast(doir.core.capi.DoirContext*) hostContext, source, sourceLen, filePath, baseByteOffset, baseLine, baseColumn, targetBlock, insertBefore);
}

private NativeFrontendBinding* findNativeFrontendBinding(ref FullContext context, const(char)[] language) {
	foreach (binding; fp.dynarray.slice(context.frontendBindings))
		if (binding !is null && fp.string.slice(binding.name) == language) return binding;
	return null;
}

private bool upsertNativeFrontend(ref FullContext context, const(char)[] language, DoirFrontendFn callback, void* userdata) @trusted {
	if (auto existing = findNativeFrontendBinding(context, language)) {
		existing.callback = callback;
		existing.userdata = userdata;
		return true;
	}
	auto created = cast(NativeFrontendBinding*) fp.pointer.allocator(null, NativeFrontendBinding.sizeof);
	if (created is null) return false;
	*created = NativeFrontendBinding.init;
	const cloned = fp.string.clone(language);
	if (cloned.isNull) {
		cast(void) fp.pointer.allocator(created, 0);
		return false;
	}
	created.name = cast(fp.string.String) cloned.get;
	created.callback = callback;
	created.userdata = userdata;
	if (!fp.dynarray.pushBack(context.frontendBindings, created)) {
		fp.string.free(created.name);
		cast(void) fp.pointer.allocator(created, 0);
		return false;
	}
	return true;
}

private bool upsertNativeExtension(ref FullContext context, const(char)[] extension, const(char)[] language) @trusted {
	foreach (ref item; fp.dynarray.slice(context.frontendExtensions)) {
		if (fp.string.slice(item.extension) != extension) continue;
		const cloned = fp.string.clone(language);
		if (cloned.isNull) return false;
		fp.string.free(item.language);
		item.language = cast(fp.string.String) cloned.get;
		return true;
	}
	const extCopy = fp.string.clone(extension);
	const langCopy = fp.string.clone(language);
	if (extCopy.isNull || langCopy.isNull) {
		if (!extCopy.isNull) fp.string.free(cast(fp.string.String) extCopy.get);
		if (!langCopy.isNull) fp.string.free(cast(fp.string.String) langCopy.get);
		return false;
	}
	auto entry = NativeExtensionBinding(cast(fp.string.String) extCopy.get, cast(fp.string.String) langCopy.get);
	if (!fp.dynarray.pushBack(context.frontendExtensions, entry)) {
		fp.string.free(entry.extension);
		fp.string.free(entry.language);
		return false;
	}
	return true;
}

private void syncNativeFrontendsToBuild(ref FullContext context, ref doir.build.Build build) @trusted {
	build.nativeFrontendContext = &context.header;
	foreach (binding; fp.dynarray.slice(context.frontendBindings))
		if (binding !is null)
			cast(void) doir.frontend.registerNativeFrontend(build.frontends, fp.string.slice(binding.name), &nativeFrontendTrampoline, binding);
	foreach (ref ext; fp.dynarray.slice(context.frontendExtensions))
		cast(void) doir.frontend.registerExtension(build.frontends, fp.string.slice(ext.extension), fp.string.slice(ext.language), ecrs.registry.invalidEntity);
}

private void configureBuildRuntime(ref FullContext context, ref doir.build.Build build) @trusted {
	build.comptime.host = context.comptimeHost;
	if (context.timeoutNs != 0) build.comptime.timeout = cast(double) context.timeoutNs / 1e9;
	build.semantics.evaluation.disableLoweringProvenance = context.disableLoweringProvenance;
	syncNativeFrontendsToBuild(context, build);
	if (context.readFileFn !is null) {
		build.semantics.evaluation.readFileHook = &fullReadFileHook;
		build.semantics.evaluation.readFileContext = &context;
	}
}

private int initJitOnBuild(ref FullContext context, ref doir.build.Build build, ref doir.core.jit.Jit jit, ref doir.core.jit_native.NativeJitContext nativeContext, ref ecrs.registry.EntityId targetRoot, ref bool nativeActive) @trusted {
	doir.core.jit.free(jit);
	jit = doir.core.jit.create(build.semantics.evaluation);
	nativeActive = false;

	immutable wantMizu = context.comptimeHost == doir.comptime.ComptimeHost.mizu
		|| (build.comptime.jitBackendRoot != ecrs.registry.invalidEntity && doir.core.jit_native.isMizuTarget(build.semantics.evaluation, build.comptime.jitBackendRoot));
	if (!wantMizu && doir.core.jit_native.supported) {
		bool targetReady = false;
		if (build.comptime.jitBackendRoot != ecrs.registry.invalidEntity) {
			targetRoot = build.comptime.jitBackendRoot;
			targetReady = true;
		} else if (fp.dynarray.size(context.cachedBackendBytes) != 0) {
			targetReady = doir.core.jit_native.loadComptimeTargetFromBytes(build.semantics.evaluation, fp.dynarray.slice(context.cachedBackendBytes), "reference/backends.comptime_x64.bin.doir", targetRoot);
		} else {
			const dir = fp.string.size(context.backendDir) != 0 ? fp.string.slice(context.backendDir) : fp.string.slice(context.preludeDir);
			const diskCache = doir.module_cache.backendDiskCache(&build.moduleCache);
			targetReady = doir.core.jit_native.ensureDefaultComptimeTarget(build.semantics.evaluation, dir, &diskCache, targetRoot);
		}
		if (targetReady) {
			nativeContext = doir.core.jit_native.NativeJitContext(&build.semantics.evaluation, targetRoot);
			nativeActive = doir.core.jit.setNativeEngine(jit, doir.core.jit_native.nativeEngine(), &nativeContext);
		}
	}
	syncExternalsToJit(context, jit);
	pushFullJitConfig(context, jit);
	return doir.core.capi.DoirStatus.DOIR_OK;
}

private void syncExternalsToJit(ref FullContext context, ref doir.core.jit.Jit jit) {
	foreach (binding; fp.dynarray.slice(context.hostBindings))
		if (binding !is null)
			cast(void) doir.core.jit.registerHostFunction(jit, fp.string.slice(binding.name), &doir.core.capi.hostExternalTrampoline, binding);
	foreach (ref entry; fp.dynarray.slice(context.nativeBindings))
		cast(void) doir.core.jit.registerNativeFunction(jit, fp.string.slice(entry.name), entry.nativeEntry);
}

private void pushFullJitConfig(ref FullContext context, ref doir.core.jit.Jit jit) {
	doir.core.jit.JitComptimeConfig config;
	config.timeoutNs = context.timeoutNs;
	config.enableDeadlinePoll = context.timeoutNs != 0;
	config.osTable = &context.osTable;
	config.comptimeMode = false;
	doir.core.jit.setComptimeConfig(jit, config);
}

private doir.core.jit.Jit* activeJit(FullContext* context) {
	return context.customMode ? &context.customJit : &context.baseJit;
}

private const(doir.core.jit.Jit)* activeConstJit(const(FullContext)* context) {
	return context.customMode ? &context.customJit : &context.baseJit;
}

private doir.build.Build* activeBuild(FullContext* context) {
	return context.customMode ? &context.customBuild : &context.baseBuild;
}

private const(doir.build.Build)* activeConstBuild(const(FullContext)* context) {
	return context.customMode ? &context.customBuild : &context.baseBuild;
}

private bool needsCustomTowerBuild(const(char)[] source) {
	return fp.string.contains(source, "compiler.levels.", 0)
		|| fp.string.contains(source, "compiler.jit_backend", 0)
		|| fp.string.startsWith(source, "// backends:");
}


// --- incremental shared-base loading & selective re-JIT invalidation ---------

private void clearBuildEvalDiagnostics(ref doir.core.evaluation.Evaluation evaluation) {
	foreach (ref item; fp.dynarray.slice(evaluation.diagnostics))
		doir.core.diagnostics.free(item);
	fp.dynarray.clear(evaluation.diagnostics);
	evaluation.pendingAt = ecrs.registry.invalidEntity;
	evaluation.pendingReason = null;
	evaluation.refused = false;
}

private bool syncDocumentFileEntry(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId root, const(char)[] path, const(char)[] text) {
	auto ownedText = fp.string.clone(text);
	if (ownedText.isNull && text.length != 0) return false;
	foreach (ref file; fp.dynarray.slice(evaluation.files)) {
		if (file.root != root) continue;
		fp.string.free(file.text);
		file.text = ownedText.isNull ? fp.string.String.init : ownedText.get;
		return true;
	}
	if (doir.core.evaluation.addFile(evaluation, root, path, ownedText.isNull ? fp.string.String.init : ownedText.get))
		return true;
	if (!ownedText.isNull) fp.string.free(ownedText.get);
	return false;
}

private ecrs.registry.EntityId enclosingTopLevel(ref const ecrs.context.Context store, ecrs.registry.EntityId programRoot, ecrs.registry.EntityId entity) {
	ecrs.registry.EntityId cursor = entity;
	foreach (_; 0 .. 128) {
		if (cursor == ecrs.registry.invalidEntity || cursor == programRoot) return ecrs.registry.invalidEntity;
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(store, cursor);
		if (parent is null) return ecrs.registry.invalidEntity;
		if (parent.parent == programRoot) return cursor;
		cursor = parent.parent;
	}
	return ecrs.registry.invalidEntity;
}

private void invalidateDependentQueries(ref FullContext context, ecrs.registry.EntityId entity, ecrs.registry.EntityId programRoot) {
	const readers = ecrs.context.findComponent!(doir.components.query.ReadBy)(context.store, entity);
	if (readers is null) return;
	foreach (reader; fp.dynarray.slice(readers.related)) {
		const evalKey = ecrs.context.findComponent!(doir.components.query.QueryKey!(doir.semantics.Evaluate))(context.store, reader);
		if (evalKey is null) continue;
		immutable top = enclosingTopLevel(context.store, programRoot, evalKey.key.related[0]);
		if (top != ecrs.registry.invalidEntity)
			cast(void) doir.core.jit.invalidateRoutine(context.baseJit, top);
	}
}

private void invalidateChangedBaseSlots(ref FullContext context, ecrs.registry.EntityId programRoot, bool forceAll) {
	const delta = doir.query.changesSince(context.engine, context.changeCursor);
	context.changeCursor = delta.next;
	if (forceAll || !delta.complete) {
		doir.core.jit.invalidateAllSlots(context.baseJit);
		return;
	}
	foreach (entity; delta.entities) {
		immutable top = enclosingTopLevel(context.store, programRoot, entity);
		if (top != ecrs.registry.invalidEntity)
			cast(void) doir.core.jit.invalidateRoutine(context.baseJit, top);
		invalidateDependentQueries(context, entity, programRoot);
	}
	// Invalidate any compiled slot whose routine was removed from the root block.
	const rootBlock = ecrs.context.findComponent!(doir.core.components.ast.Block)(context.store, programRoot);
	if (rootBlock is null) return;
	const entries = fp.dynarray.slice(rootBlock.related);
	foreach (ref record; fp.dynarray.slice(context.baseJit.slots)) {
		if (!record.compiled) continue;
		if (record.isProgramRoot) {
			if (delta.entities.length != 0) cast(void) doir.core.jit.invalidateRoutine(context.baseJit, record.routine);
			continue;
		}
		bool present = false;
		foreach (entry; entries) {
			if (entry == record.routine) {
				present = true;
				break;
			}
		}
		if (!present) cast(void) doir.core.jit.invalidateRoutine(context.baseJit, record.routine);
	}
}

private int finishIncrementalDocument(ref FullContext context, const(char)[] path, bool forceInvalidateAll) {
	immutable root = doir.source.rootOf(context.engine, context.activeFile);
	context.activeRoot = root;
	const rope = doir.source.textOf(context.engine, context.activeFile);
	auto flat = fp.rope.text(rope, 0, fp.rope.size(rope));
	if (flat.isNull && fp.rope.size(rope) != 0) return doir.core.capi.DoirStatus.DOIR_ERR_OOM;
	scope(exit) if (!flat.isNull) fp.string.free(flat.get);
	if (!syncDocumentFileEntry(context.baseBuild.semantics.evaluation, root, path, flat.isNull ? null : fp.string.slice(flat.get)))
		return doir.core.capi.DoirStatus.DOIR_ERR_OOM;

	clearBuildEvalDiagnostics(context.baseBuild.semantics.evaluation);
	doir.core.jit.clearLastTrap(context.baseJit);

	if (doir.source.syntaxErrorCount(context.engine, context.activeFile) > 0) {
		collectFullDiagnostics(context);
		return doir.core.capi.DoirStatus.DOIR_ERR_PARSE;
	}
	if (!doir.core.paste.pasteFiles(context.baseBuild.semantics.evaluation, root)) {
		collectFullDiagnostics(context);
		return doir.core.capi.DoirStatus.DOIR_ERR_IO;
	}
	if (!doir.build.evaluateDocument(context.baseBuild, root))
		return doir.core.capi.DoirStatus.DOIR_ERR_OOM;
	if (!doir.build.gatherDiagnostics(context.baseBuild))
		return doir.core.capi.DoirStatus.DOIR_ERR_OOM;
	collectFullDiagnostics(context);
	foreach (ref item; fp.dynarray.slice(context.baseBuild.semantics.evaluation.diagnostics))
		if (item.kind == diagnose.Kind.error) return doir.core.capi.DoirStatus.DOIR_ERR_SEMANTIC;
	invalidateChangedBaseSlots(context, root, forceInvalidateAll);
	return doir.core.capi.DoirStatus.DOIR_OK;
}

private int loadCustomTowerDocument(ref FullContext context, const(char)[] path, const(char)[] source) {
	doir.core.jit.free(context.customJit);
	if (context.customMode) doir.build.free(context.customBuild);
	context.customBuild = doir.build.Build.init;
	context.customBackendTarget = ecrs.registry.invalidEntity;
	context.customMode = true;
	++context.customRevision;

	fp.string.free(context.customPath);
	fp.string.free(context.customText);
	const copiedPath = fp.string.clone(path);
	const copiedText = fp.string.clone(source);
	if ((copiedPath.isNull && path.length != 0) || (copiedText.isNull && source.length != 0))
		return doir.core.capi.DoirStatus.DOIR_ERR_OOM;
	if (!copiedPath.isNull) context.customPath = cast(fp.string.String) copiedPath.get;
	if (!copiedText.isNull) context.customText = cast(fp.string.String) copiedText.get;

	if (!doir.build.open(context.customBuild, preludeOf(context), path, source, doir.build.Role.program))
		return doir.core.capi.DoirStatus.DOIR_ERR_OOM;
	configureBuildRuntime(context, context.customBuild);
	immutable outcome = doir.build.evaluateForJit(context.customBuild);
	collectFullDiagnostics(context);
	if (outcome == doir.build.Outcome.refused) return doir.core.capi.DoirStatus.DOIR_ERR_OOM;
	if (outcome == doir.build.Outcome.pending) return doir.core.capi.DoirStatus.DOIR_ERR_UNSUPPORTED;
	if (outcome == doir.build.Outcome.failed) {
		foreach (file; fp.dynarray.slice(context.customBuild.committedFiles))
			if (doir.source.syntaxErrorCount(*context.customBuild.activeEngine, file) > 0)
				return doir.core.capi.DoirStatus.DOIR_ERR_PARSE;
		return doir.core.capi.DoirStatus.DOIR_ERR_SEMANTIC;
	}
	return initJitOnBuild(context, context.customBuild, context.customJit, context.customNativeContext, context.customBackendTarget, context.customNativeActive);
}

private int loadForeignBaseDocument(ref FullContext context, const(char)[] path, const(char)[] source) {
	doir.query.beginRevision(context.engine);
	immutable root = doir.build.createForeignDocumentRoot(context.engine, context.strings, path, source);
	if (root == ecrs.registry.invalidEntity) return doir.core.capi.DoirStatus.DOIR_ERR_OOM;
	context.activeFile = ecrs.registry.invalidEntity;
	context.activeRoot = root;
	fp.string.free(context.activePath);
	const cloned = fp.string.clone(path);
	if (cloned.isNull) return doir.core.capi.DoirStatus.DOIR_ERR_OOM;
	context.activePath = cast(fp.string.String) cloned.get;
	if (!syncDocumentFileEntry(context.baseBuild.semantics.evaluation, root, path, source))
		return doir.core.capi.DoirStatus.DOIR_ERR_OOM;
	clearBuildEvalDiagnostics(context.baseBuild.semantics.evaluation);
	doir.core.jit.clearLastTrap(context.baseJit);
	if (!doir.build.evaluateDocument(context.baseBuild, root))
		return doir.core.capi.DoirStatus.DOIR_ERR_OOM;
	if (!doir.build.gatherDiagnostics(context.baseBuild))
		return doir.core.capi.DoirStatus.DOIR_ERR_OOM;
	collectFullDiagnostics(context);
	foreach (ref item; fp.dynarray.slice(context.baseBuild.semantics.evaluation.diagnostics))
		if (item.kind == diagnose.Kind.error) return doir.core.capi.DoirStatus.DOIR_ERR_SEMANTIC;
	invalidateChangedBaseSlots(context, root, true);
	return doir.core.capi.DoirStatus.DOIR_OK;
}

private int fullReloadSource(ref FullContext context, const(char)[] path, const(char)[] newSource) {
	if (context.customMode || needsCustomTowerBuild(newSource))
		return loadCustomTowerDocument(context, path, newSource);
	if (doir.build.isForeignSourcePath(path)) {
		if (doir.frontend.findFrontendForPath(context.baseBuild.frontends, path) !is null)
			return loadForeignBaseDocument(context, path, newSource);
		return loadCustomTowerDocument(context, path, newSource);
	}
	bool switchedFile = false;
	if (context.activeFile == ecrs.registry.invalidEntity || fp.string.slice(context.activePath) != path) {
		context.activeFile = doir.source.addFile(context.engine, context.strings, path);
		if (context.activeFile == ecrs.registry.invalidEntity) return doir.core.capi.DoirStatus.DOIR_ERR_OOM;
		fp.string.free(context.activePath);
		const cloned = fp.string.clone(path);
		if (cloned.isNull) return doir.core.capi.DoirStatus.DOIR_ERR_OOM;
		context.activePath = cast(fp.string.String) cloned.get;
		switchedFile = true;
	}
	if (doir.source.commit(context.engine, context.strings, context.activeFile, newSource, doir.parser.LanguageMode.record) == fp.pointer.allocationRefused)
		return doir.core.capi.DoirStatus.DOIR_ERR_OOM;
	return finishIncrementalDocument(context, path, switchedFile);
}

private int fullEditSource(ref FullContext context, const(char)[] path, size_t byteStart, size_t byteEnd, const(char)[] replacement) {
	if (context.customMode) {
		const existing = fp.string.slice(context.customText);
		if (byteEnd > existing.length) return doir.core.capi.DoirStatus.DOIR_ERR_INVALID_ARG;
		fp.string.String rebuilt;
		scope(exit) fp.string.free(rebuilt);
		if (!fp.string.concatenate(rebuilt, existing[0 .. byteStart])
			|| !fp.string.concatenate(rebuilt, replacement)
			|| !fp.string.concatenate(rebuilt, existing[byteEnd .. $]))
			return doir.core.capi.DoirStatus.DOIR_ERR_OOM;
		return loadCustomTowerDocument(context, path, fp.string.slice(rebuilt));
	}
	if (context.activeFile == ecrs.registry.invalidEntity || fp.string.slice(context.activePath) != path)
		return doir.core.capi.DoirStatus.DOIR_ERR_NOT_FOUND;
	const current = doir.source.textOf(context.engine, context.activeFile);
	if (byteEnd > fp.rope.size(current)) return doir.core.capi.DoirStatus.DOIR_ERR_INVALID_ARG;
	if (doir.source.commitEdit(context.engine, context.strings, context.activeFile, byteStart, byteEnd, replacement, doir.parser.LanguageMode.record) == fp.pointer.allocationRefused)
		return doir.core.capi.DoirStatus.DOIR_ERR_OOM;
	return finishIncrementalDocument(context, path, false);
}


// --- ContextOps implementation for FullContext -------------------------------

private void fullDestroy(doir.core.capi.DoirContext* raw) @trusted {
	auto context = cast(FullContext*) raw;
	if (context is null) return;
	doir.core.jit.free(context.customJit);
	if (context.customMode) doir.build.free(context.customBuild);
	doir.core.jit.free(context.baseJit);
	if (context.baseBuild.activeEngine !is null) doir.build.free(context.baseBuild);
	if (context.engine.store !is null) doir.query.free(context.engine);
	doir.core.strings.free(context.strings);
	ecrs.context.free(context.store);
	foreach (binding; fp.dynarray.slice(context.hostBindings)) {
		if (binding !is null) {
			fp.string.free(binding.name);
			cast(void) fp.pointer.allocator(binding, 0);
		}
	}
	fp.dynarray.free(context.hostBindings);
	foreach (ref entry; fp.dynarray.slice(context.nativeBindings))
		fp.string.free(entry.name);
	fp.dynarray.free(context.nativeBindings);
	foreach (binding; fp.dynarray.slice(context.frontendBindings)) {
		if (binding !is null) {
			fp.string.free(binding.name);
			cast(void) fp.pointer.allocator(binding, 0);
		}
	}
	fp.dynarray.free(context.frontendBindings);
	foreach (ref ext; fp.dynarray.slice(context.frontendExtensions)) {
		fp.string.free(ext.extension);
		fp.string.free(ext.language);
	}
	fp.dynarray.free(context.frontendExtensions);
	doir.core.capi.freeCachedDiagnostics(context.diagnostics);
	fp.string.free(context.activePath);
	fp.string.free(context.customPath);
	fp.string.free(context.customText);
	fp.string.free(context.preludeDir);
	fp.string.free(context.backendDir);
	fp.string.free(context.moduleRoot);
	fp.dynarray.free(context.cachedBackendBytes);
	fp.string.free(context.lastTrapOwned);
	cast(void) fp.pointer.allocator(context, 0);
}

// wrapper: ContextOps vtable slot for FullContext tier
private int fullTier(const(doir.core.capi.DoirContext)*) {
	return doir.core.capi.DoirJitTier.DOIR_JIT_FULL;
}

private const(char)* fullBackendName(const(doir.core.capi.DoirContext)* raw) @trusted {
	static immutable char[5] mizuName = "mizu\0";
	static immutable char[4] x64Name = "x64\0";
	const context = cast(const(FullContext)*) raw;
	immutable isNative = context.customMode ? context.customNativeActive : context.baseNativeActive;
	return isNative ? x64Name.ptr : mizuName.ptr;
}

private int fullRegisterHostFn(doir.core.capi.DoirContext* raw, const(char)[] name, doir.core.capi.DoirHostFn callback, void* userdata) @trusted {
	auto context = cast(FullContext*) raw;
	doir.core.capi.HostFnBinding* chosen = null;
	foreach (binding; fp.dynarray.slice(context.hostBindings)) {
		if (binding !is null && fp.string.slice(binding.name) == name) {
			binding.callback = callback;
			binding.userdata = userdata;
			chosen = binding;
			break;
		}
	}
	if (chosen is null) {
		chosen = cast(doir.core.capi.HostFnBinding*) fp.pointer.allocator(null, doir.core.capi.HostFnBinding.sizeof);
		if (chosen is null) return doir.core.capi.DoirStatus.DOIR_ERR_OOM;
		*chosen = doir.core.capi.HostFnBinding.init;
		const cloned = fp.string.clone(name);
		if (cloned.isNull) {
			cast(void) fp.pointer.allocator(chosen, 0);
			return doir.core.capi.DoirStatus.DOIR_ERR_OOM;
		}
		chosen.name = cast(fp.string.String) cloned.get;
		chosen.callback = callback;
		chosen.userdata = userdata;
		if (!fp.dynarray.pushBack(context.hostBindings, chosen)) {
			fp.string.free(chosen.name);
			cast(void) fp.pointer.allocator(chosen, 0);
			return doir.core.capi.DoirStatus.DOIR_ERR_OOM;
		}
	}
	return doir.core.jit.registerHostFunction(*activeJit(context), name, &doir.core.capi.hostExternalTrampoline, chosen)
		? doir.core.capi.DoirStatus.DOIR_OK : doir.core.capi.DoirStatus.DOIR_ERR_OOM;
}

private int fullRegisterNativeFn(doir.core.capi.DoirContext* raw, const(char)[] name, void* nativeEntry) @trusted {
	auto context = cast(FullContext*) raw;
	bool found = false;
	foreach (ref entry; fp.dynarray.slice(context.nativeBindings)) {
		if (fp.string.slice(entry.name) == name) {
			entry.nativeEntry = nativeEntry;
			found = true;
			break;
		}
	}
	if (!found) {
		const cloned = fp.string.clone(name);
		if (cloned.isNull) return doir.core.capi.DoirStatus.DOIR_ERR_OOM;
		NativeFnBinding record = NativeFnBinding(cast(fp.string.String) cloned.get, nativeEntry);
		if (!fp.dynarray.pushBack(context.nativeBindings, record)) {
			fp.string.free(record.name);
			return doir.core.capi.DoirStatus.DOIR_ERR_OOM;
		}
	}
	return doir.core.jit.registerNativeFunction(*activeJit(context), name, nativeEntry)
		? doir.core.capi.DoirStatus.DOIR_OK : doir.core.capi.DoirStatus.DOIR_ERR_OOM;
}

private int fullLoadSource(doir.core.capi.DoirContext* raw, const(char)[] virtualPath, const(char)[] source) @trusted {
	auto context = cast(FullContext*) raw;
	if (needsCustomTowerBuild(source))
		return loadCustomTowerDocument(*context, virtualPath, source);
	if (context.customMode) {
		doir.core.jit.free(context.customJit);
		doir.build.free(context.customBuild);
		context.customBuild = doir.build.Build.init;
		context.customMode = false;
	}
	return fullReloadSource(*context, virtualPath, source);
}

private int fullLoadFile(doir.core.capi.DoirContext* raw, const(char)[] path) @trusted {
	auto context = cast(FullContext*) raw;
	auto read = doir.core.evaluation.readSourceFile(activeBuild(context).semantics.evaluation, path);
	if (read.isNull) return doir.core.capi.DoirStatus.DOIR_ERR_IO;
	scope(exit) fp.string.free(read.get);
	return fullLoadSource(raw, path, fp.string.slice(read.get));
}

private int fullCompileAll(doir.core.capi.DoirContext* raw) @trusted {
	auto context = cast(FullContext*) raw;
	auto jit = activeJit(context);
	immutable ok = doir.core.jit.compileAll(*jit);
	collectFullDiagnostics(*context);
	return ok ? doir.core.capi.DoirStatus.DOIR_OK : doir.core.capi.DoirStatus.DOIR_ERR_COMPILE;
}

private int fullCompileFunction(doir.core.capi.DoirContext* raw, const(char)[] name) @trusted {
	auto context = cast(FullContext*) raw;
	auto jit = activeJit(context);
	immutable routine = doir.core.jit.findTopLevelFunction(*jit, name);
	if (routine == ecrs.registry.invalidEntity) return doir.core.capi.DoirStatus.DOIR_ERR_NOT_FOUND;
	immutable ok = doir.core.jit.compileFunction(*jit, routine, null);
	collectFullDiagnostics(*context);
	return ok ? doir.core.capi.DoirStatus.DOIR_OK : doir.core.capi.DoirStatus.DOIR_ERR_COMPILE;
}

private bool fullHasFunction(const(doir.core.capi.DoirContext)* raw, const(char)[] name) @trusted {
	const context = cast(const(FullContext)*) raw;
	return doir.core.jit.findTopLevelFunction(*activeConstJit(context), name) != ecrs.registry.invalidEntity;
}

private int fullRunProgram(doir.core.capi.DoirContext* raw, doir.core.capi.DoirValue* outResult) @trusted {
	auto context = cast(FullContext*) raw;
	auto jit = activeJit(context);
	ulong resultBits;
	resultBits = 0;
	if (!doir.core.jit.callProgram(*jit, resultBits)) {
		collectFullDiagnostics(*context);
		return doir.core.jit.lastTrapCode(*jit) != doir.core.jit.TrapCode.none
			? doir.core.capi.DoirStatus.DOIR_ERR_TRAP : doir.core.capi.DoirStatus.DOIR_ERR_COMPILE;
	}
	if (outResult !is null) {
		outResult.kind = doir.core.capi.DoirValueKind.DOIR_VAL_VOID;
		outResult.as.raw = 0;
	}
	return doir.core.capi.DoirStatus.DOIR_OK;
}

private int fullCall(doir.core.capi.DoirContext* raw, const(char)[] name, const(doir.core.capi.DoirValue)* arguments, size_t argCount, doir.core.capi.DoirValue* outResult) @trusted {
	auto context = cast(FullContext*) raw;
	auto jit = activeJit(context);
	auto build = activeBuild(context);
	immutable routine = doir.core.jit.findTopLevelFunction(*jit, name);
	if (routine == ecrs.registry.invalidEntity) return doir.core.capi.DoirStatus.DOIR_ERR_NOT_FOUND;
	doir.core.jit.FunctionSignature signature;
	if (!doir.core.jit.signatureOf(build.semantics.evaluation, routine, signature))
		return doir.core.capi.DoirStatus.DOIR_ERR_UNSUPPORTED;
	if (argCount != signature.paramCount) return doir.core.capi.DoirStatus.DOIR_ERR_ARITY_MISMATCH;
	ulong[doir.core.lowering.maxArguments] rawArgs = 0;
	foreach (i; 0 .. argCount)
		if (!doir.core.capi.doirValueToBits(signature.paramKinds[i], arguments[i], rawArgs[i]))
			return doir.core.capi.DoirStatus.DOIR_ERR_TYPE_MISMATCH;
	ulong resultBits;
	resultBits = 0;
	if (!doir.core.jit.call(*jit, routine, argCount == 0 ? null : rawArgs[0 .. argCount], resultBits)) {
		collectFullDiagnostics(*context);
		return doir.core.jit.lastTrapCode(*jit) != doir.core.jit.TrapCode.none
			? doir.core.capi.DoirStatus.DOIR_ERR_TRAP : doir.core.capi.DoirStatus.DOIR_ERR_COMPILE;
	}
	if (outResult !is null) *outResult = doir.core.capi.bitsToDoirValue(signature.returnKind, resultBits);
	return doir.core.capi.DoirStatus.DOIR_OK;
}

private int fullCallRaw(doir.core.capi.DoirContext* raw, const(char)[] name, const(ulong)* rawArgs, size_t argCount, ulong* outRawResult) @trusted {
	auto context = cast(FullContext*) raw;
	auto jit = activeJit(context);
	auto build = activeBuild(context);
	immutable routine = doir.core.jit.findTopLevelFunction(*jit, name);
	if (routine == ecrs.registry.invalidEntity) return doir.core.capi.DoirStatus.DOIR_ERR_NOT_FOUND;
	if (argCount > doir.core.lowering.maxArguments) return doir.core.capi.DoirStatus.DOIR_ERR_ARITY_MISMATCH;
	doir.core.jit.FunctionSignature signature;
	if (doir.core.jit.signatureOf(build.semantics.evaluation, routine, signature) && argCount != signature.paramCount)
		return doir.core.capi.DoirStatus.DOIR_ERR_ARITY_MISMATCH;
	ulong resultBits;
	resultBits = 0;
	if (!doir.core.jit.call(*jit, routine, argCount == 0 ? null : rawArgs[0 .. argCount], resultBits)) {
		collectFullDiagnostics(*context);
		return doir.core.jit.lastTrapCode(*jit) != doir.core.jit.TrapCode.none
			? doir.core.capi.DoirStatus.DOIR_ERR_TRAP : doir.core.capi.DoirStatus.DOIR_ERR_COMPILE;
	}
	if (outRawResult !is null) *outRawResult = resultBits;
	return doir.core.capi.DoirStatus.DOIR_OK;
}

private void* fullAddressOf(doir.core.capi.DoirContext* raw, const(char)[] name) @trusted {
	auto context = cast(FullContext*) raw;
	auto jit = activeJit(context);
	immutable routine = doir.core.jit.findTopLevelFunction(*jit, name);
	if (routine == ecrs.registry.invalidEntity) return null;
	if (!doir.core.jit.compileFunction(*jit, routine, null)) {
		collectFullDiagnostics(*context);
		return null;
	}
	return doir.core.jit.addressOf(*jit, routine);
}

private int fullSetTimeoutNs(doir.core.capi.DoirContext* raw, ulong timeoutNs) @trusted {
	auto context = cast(FullContext*) raw;
	auto jit = activeJit(context);
	immutable wasPolling = jit.comptimeConfig.enableDeadlinePoll;
	context.timeoutNs = timeoutNs;
	activeBuild(context).comptime.timeout = timeoutNs == 0 ? 0.0 : cast(double) timeoutNs / 1e9;
	pushFullJitConfig(*context, *jit);
	if (!wasPolling && timeoutNs != 0)
		doir.core.jit.invalidateAllSlots(*jit);
	return doir.core.capi.DoirStatus.DOIR_OK;
}

private int fullSetOsPolicy(doir.core.capi.DoirContext* raw, uint osPolicy) @trusted {
	auto context = cast(FullContext*) raw;
	context.osPolicy = osPolicy;
	context.osTable = doir.core.std.os.sandboxedOsTable(osPolicy);
	pushFullJitConfig(*context, *activeJit(context));
	return doir.core.capi.DoirStatus.DOIR_OK;
}

private doir.core.capi.DoirTrap fullLastTrap(const(doir.core.capi.DoirContext)* raw) @trusted {
	auto context = cast(FullContext*) raw;
	auto jit = activeJit(context);
	immutable trap = doir.core.jit.lastTrapCode(*jit);
	if (trap == doir.core.jit.TrapCode.none) return doir.core.capi.DoirTrap.init;
	const failure = doir.core.jit.lastFailure(*jit);
	fp.string.free(context.lastTrapOwned);
	if (failure.length != 0) {
		const cloned = fp.string.clone(failure);
		if (!cloned.isNull) context.lastTrapOwned = cast(fp.string.String) cloned.get;
	}
	const owned = fp.string.slice(context.lastTrapOwned);
	return doir.core.capi.DoirTrap(doir.core.capi.toCTrapCode(trap), owned.length != 0 ? owned.ptr : null, owned.length);
}

private void fullClearTrap(doir.core.capi.DoirContext* raw) @trusted {
	auto context = cast(FullContext*) raw;
	doir.core.jit.clearLastTrap(*activeJit(context));
	fp.string.free(context.lastTrapOwned);
}

// wrapper: ContextOps vtable slot for FullContext diagnostic count
private size_t fullDiagnosticCount(const(doir.core.capi.DoirContext)* raw) @trusted {
	return fp.dynarray.size((cast(const(FullContext)*) raw).diagnostics);
}

private int fullDiagnosticAt(const(doir.core.capi.DoirContext)* raw, size_t index, doir.core.capi.DoirDiagnostic* outDiag) @trusted {
	const context = cast(const(FullContext)*) raw;
	if (index >= fp.dynarray.size(context.diagnostics)) return doir.core.capi.DoirStatus.DOIR_ERR_INVALID_ARG;
	const item = &context.diagnostics[index];
	const messageSlice = fp.string.slice(item.message);
	const hintSlice = fp.string.slice(item.hint);
	const fileSlice = fp.string.slice(item.file);
	outDiag.severity = item.severity;
	outDiag.message = messageSlice.length != 0 ? messageSlice.ptr : null;
	outDiag.message_len = messageSlice.length;
	outDiag.hint = hintSlice.length != 0 ? hintSlice.ptr : null;
	outDiag.hint_len = hintSlice.length;
	outDiag.file = fileSlice.length != 0 ? fileSlice.ptr : null;
	outDiag.file_len = fileSlice.length;
	outDiag.line = item.line;
	outDiag.column = item.column;
	return doir.core.capi.DoirStatus.DOIR_OK;
}

private char* fullDiagnosticsText(const(doir.core.capi.DoirContext)* raw, diagnose.render.ColorMode colorMode) @trusted {
	const context = cast(const(FullContext)*) raw;
	diagnose.Manager manager;
	scope(exit) diagnose.free(manager);
	if (!populateFullDiagnoseManager(*context, manager)) return null;
	immutable config = diagnose.render.RenderConfig(4, colorMode, diagnose.render.CharSet.unicode);
	auto rendered = diagnose.render.render(manager, config);
	if (rendered.isNull) return null;
	scope(exit) fp.string.free(rendered.get);
	return doir.core.capi.allocCString(fp.string.slice(rendered.get));
}

private int fullExportStdBin(doir.core.capi.DoirContext* raw, ubyte** outBytes, size_t* outLen) @trusted {
	auto context = cast(FullContext*) raw;
	auto build = activeBuild(context);
	if (build.tower.standard >= fp.dynarray.size(build.tower.levels))
		return doir.core.capi.DoirStatus.DOIR_ERR_INVALID_ARG;
	immutable stdRoot = build.tower.levels[build.tower.standard].root;
	doir.core.modules.WriteOptions writeOpts;
	writeOpts.sourcePath = "std/standard.doir";
	writeOpts.includeAll = true;
	writeOpts.eagerBodies = true;
	writeOpts.overrideSensitivity = true;
	writeOpts.targetSensitivity = doir.core.evaluation.TargetSensitivity.machineNamespace;
	writeOpts.targetFingerprint = 1;
	auto written = doir.core.modules.writeModule(build.semantics.evaluation, stdRoot, writeOpts);
	if (written.isNull) return doir.core.capi.DoirStatus.DOIR_ERR_COMPILE;
	scope(exit) doir.core.modules.free(written.get);
	return doir.core.capi.allocCBytes(fp.dynarray.slice(written.get.bytes), outBytes, outLen);
}

private int fullExportBackendBin(doir.core.capi.DoirContext* raw, ubyte** outBytes, size_t* outLen) @trusted {
	auto context = cast(FullContext*) raw;
	if (fp.dynarray.size(context.cachedBackendBytes) != 0)
		return doir.core.capi.allocCBytes(fp.dynarray.slice(context.cachedBackendBytes), outBytes, outLen);
	const dir = fp.string.size(context.backendDir) != 0 ? fp.string.slice(context.backendDir) : fp.string.slice(context.preludeDir);
	auto build = activeBuild(context);
	const diskCache = doir.module_cache.backendDiskCache(&build.moduleCache);
	fp.dynarray.DynamicArray!ubyte bytes;
	scope(exit) fp.dynarray.free(bytes);
	if (!doir.core.jit_native.exportDefaultBackendBytes(build.semantics.evaluation, dir, &diskCache, bytes))
		return doir.core.capi.DoirStatus.DOIR_ERR_IO;
	return doir.core.capi.allocCBytes(fp.dynarray.slice(bytes), outBytes, outLen);
}

// wrapper: ContextOps vtable slot returning FullContext's evaluation for `doir_builder_*`
private doir.core.evaluation.Evaluation* fullBuilderEvaluation(doir.core.capi.DoirContext* raw) @trusted {
	return &activeBuild(cast(FullContext*) raw).semantics.evaluation;
}

private ecrs.registry.EntityId fullBuilderRoot(doir.core.capi.DoirContext* raw) @trusted {
	auto context = cast(FullContext*) raw;
	if (!context.customMode && context.activeRoot != ecrs.registry.invalidEntity)
		return context.activeRoot;
	if (fullLoadSource(raw, "<builder>", "") != doir.core.capi.DoirStatus.DOIR_OK)
		return ecrs.registry.invalidEntity;
	return context.activeRoot;
}

private int fullBuilderFinish(doir.core.capi.DoirContext* raw) @trusted {
	auto context = cast(FullContext*) raw;
	auto build = activeBuild(context);
	immutable root = context.customMode ? build.semantics.evaluation.program : context.activeRoot;
	if (root == ecrs.registry.invalidEntity) return doir.core.capi.DoirStatus.DOIR_ERR_INVALID_ARG;
	clearBuildEvalDiagnostics(build.semantics.evaluation);
	auto jit = activeJit(context);
	doir.core.jit.clearLastTrap(*jit);
	doir.core.jit.invalidateAllSlots(*jit);
	++context.customRevision;
	immutable evaluated = !context.customMode
		? doir.build.evaluateDocument(*build, root)
		: doir.core.evaluation.evaluateFile!((ref state, declaration) => doir.query.query!(doir.semantics.Evaluate)(*build.activeEngine, doir.semantics.Evaluate.Key([declaration])) !is null)(build.semantics.evaluation, root);
	collectFullDiagnostics(*context);
	if (!evaluated) return doir.core.capi.DoirStatus.DOIR_ERR_OOM;
	foreach (ref item; fp.dynarray.slice(context.diagnostics))
		if (item.severity == doir.core.capi.DoirDiagSeverity.DOIR_DIAG_ERROR)
			return doir.core.capi.DoirStatus.DOIR_ERR_SEMANTIC;
	return doir.core.capi.DoirStatus.DOIR_OK;
}


// --- FullContext diagnostics helpers -----------------------------------------

private bool populateFullDiagnoseManager(ref const FullContext context, ref diagnose.Manager manager) @trusted {
	const build = activeConstBuild(&context);
	if (!context.customMode && context.activeFile != ecrs.registry.invalidEntity) {
		foreach (ref file; fp.dynarray.slice(build.semantics.evaluation.files))
			if (!diagnose.addSource(manager, fp.string.slice(file.path), fp.string.slice(file.text)))
				return false;
		auto mutableEngine = cast(doir.query.QueryEngine*) &context.engine;
		if (!doir.source.reportSyntaxErrors(*mutableEngine, context.activeFile, manager))
			return false;
	} else if (context.customMode) {
		auto mutableEngine = cast(doir.query.QueryEngine*) build.activeEngine;
		foreach (file; fp.dynarray.slice(build.committedFiles))
			if (!doir.source.reportSyntaxErrors(*mutableEngine, file, manager))
				return false;
	}
	return doir.build.report(*build, manager);
}

private void collectFullDiagnostics(ref FullContext context) @trusted {
	doir.core.capi.freeCachedDiagnostics(context.diagnostics);
	diagnose.Manager manager;
	scope(exit) diagnose.free(manager);
	if (!populateFullDiagnoseManager(context, manager)) return;
	foreach (ref item; fp.dynarray.slice(manager.diagnostics)) {
		doir.core.capi.CachedDiagnostic entry;
		if (item.kind == diagnose.Kind.error) entry.severity = doir.core.capi.DoirDiagSeverity.DOIR_DIAG_ERROR;
		else if (item.kind == diagnose.Kind.warning) entry.severity = doir.core.capi.DoirDiagSeverity.DOIR_DIAG_WARNING;
		else entry.severity = doir.core.capi.DoirDiagSeverity.DOIR_DIAG_INFO;
		const messageSlice = fp.string.slice(item.message);
		if (messageSlice.length != 0) entry.message = fp.string.clone(messageSlice).get(fp.string.String.init);
		const hintSlice = fp.dynarray.size(item.annotations) != 0 ? fp.string.slice(item.annotations[0].message) : fp.string.slice(item.note);
		if (hintSlice.length != 0) entry.hint = fp.string.clone(hintSlice).get(fp.string.String.init);
		const fileSlice = item.location.lineColumn.file;
		if (fileSlice.length != 0) entry.file = fp.string.clone(fileSlice).get(fp.string.String.init);
		entry.line = item.location.lineColumn.start.line;
		entry.column = item.location.lineColumn.start.column;
		if (!fp.dynarray.pushBack(context.diagnostics, entry)) {
			fp.string.free(entry.message);
			fp.string.free(entry.hint);
			fp.string.free(entry.file);
		}
	}
}


// --- tests -------------------------------------------------------------------

@system unittest { // Full JIT: incremental edit re-JIT, custom P-Full tower bind_pass lowering, host callbacks, and Ariadne diagnostics
	DoirFullOptions opts;
	doir_full_options_init(&opts);
	doir.core.capi.DoirContext* context = null;
	assert(doir_full_jit_create(&opts, &context) == doir.core.capi.DoirStatus.DOIR_OK, "creates Full JIT context");
	scope(exit) doir.core.capi.doir_context_destroy(context);
	assert(doir.core.capi.doir_context_tier(context) == doir.core.capi.DoirJitTier.DOIR_JIT_FULL, "reports DOIR_JIT_FULL");

	// 1. Incremental edit re-JITs only the edited function and bumps doir_full_revision.
	static immutable string initialSrc =
		"alpha : (x: std.numbers.u64) -> std.numbers.u64 = {\n"
		~ "\tk : std.numbers.u64 = 10\n"
		~ "\tkr : std.numbers.u64 = std.comptime_to_runtime(k)\n"
		~ "\tsum : std.numbers.u64 = std.integer.add(x, kr)\n"
		~ "\t_ : _ = std.return(sum)\n}\n"
		~ "beta : (x: std.numbers.u64) -> std.numbers.u64 = {\n"
		~ "\ta : std.numbers.u64 = alpha(x)\n"
		~ "\tone : std.numbers.u64 = 1\n"
		~ "\toner : std.numbers.u64 = std.comptime_to_runtime(one)\n"
		~ "\tsum : std.numbers.u64 = std.integer.add(a, oner)\n"
		~ "\t_ : _ = std.return(sum)\n}\n";
	assert(doir.core.capi.doir_load_source(context, "inc.doir", initialSrc.ptr, initialSrc.length) == doir.core.capi.DoirStatus.DOIR_OK, "loads initial incremental script");
	immutable rev1 = doir_full_revision(context);
	assert(rev1 > 0, "revision advances after load");

	doir.core.capi.DoirValue argument;
	argument.kind = doir.core.capi.DoirValueKind.DOIR_VAL_U64;
	argument.as.u64 = 5;
	doir.core.capi.DoirValue outVal;
	assert(doir.core.capi.doir_call(context, "beta", &argument, 1, &outVal) == doir.core.capi.DoirStatus.DOIR_OK, "calls beta before edit");
	assert(outVal.as.u64 == 16, "beta(5) == 5 + 10 + 1 == 16");

	// Edit `10` -> `25` inside `alpha` using `doir_edit_source`.
	immutable pos10 = fp.string.find(initialSrc, "10");
	assert(pos10 != fp.pointer.notFound, "locates 10 in source");
	static immutable string replacement = "25";
	assert(doir_edit_source(context, "inc.doir", pos10, pos10 + 2, replacement.ptr, replacement.length) == doir.core.capi.DoirStatus.DOIR_OK, "applies incremental byte-range edit");
	assert(doir_full_revision(context) > rev1, "revision advances after incremental edit");
	assert(doir.core.capi.doir_call(context, "beta", &argument, 1, &outVal) == doir.core.capi.DoirStatus.DOIR_OK, "calls beta after edit");
	assert(outVal.as.u64 == 31, "beta(5) == 5 + 25 + 1 == 31 after incremental re-JIT");

	// 2. Custom P-Full tower with `bind_pass` + `until_stable` rewrites `dsl.add_twenty(x)` and executes via Full JIT!
	static immutable string dslScript =
		"dsl : namespace = {\n"
		~ "\tadd_ten : (x: std.numbers.u64) -> std.numbers.u64\n"
		~ "\tadd_twenty : (x: std.numbers.u64) -> std.numbers.u64\n"
		~ "\tlower_step : (entity: std.meta.entity) -> void = {\n"
		~ "\t\tis_c : std.u1 = std.meta.ir.is_call(entity)\n"
		~ "\t\tcheck_call : block = {\n"
		~ "\t\t\tcallee : std.meta.entity = std.meta.ir.callee(entity)\n"
		~ "\t\t\ttarget20 : std.meta.entity = std.meta.entity_of(add_twenty)\n"
		~ "\t\t\tis20 : std.u1 = std.integer.is_equal(callee, target20)\n"
		~ "\t\t\tstep20 : block = {\n"
		~ "\t\t\t\tblk : std.meta.entity = std.meta.ir.parent(entity)\n"
		~ "\t\t\t\tu64_t : std.meta.entity = std.meta.entity_of(std.numbers.u64)\n"
		~ "\t\t\t\ta10 : std.meta.entity = std.meta.entity_of(add_ten)\n"
		~ "\t\t\t\tzero_idx : std.numbers.u64 = 0\n"
		~ "\t\t\t\torig_arg : std.meta.entity = std.meta.argument(entity, zero_idx)\n"
		~ "\t\t\t\tinner : std.meta.entity = std.meta.ir.create_call(blk, entity, u64_t, a10)\n"
		~ "\t\t\t\t_ : std.meta.entity = std.meta.ir.append_argument(inner, orig_arg)\n"
		~ "\t\t\t\t_ : std.meta.entity = std.meta.ir.replace_callee(entity, a10)\n"
		~ "\t\t\t\t_ : std.meta.entity = std.meta.ir.replace_argument(entity, zero_idx, inner)\n"
		~ "\t\t\t\t_ : _ = std.block_result(std.nothing)\n"
		~ "\t\t\t}\n"
		~ "\t\t\tcheck10 : block = {\n"
		~ "\t\t\t\ttarget10 : std.meta.entity = std.meta.entity_of(add_ten)\n"
		~ "\t\t\t\tis10 : std.u1 = std.integer.is_equal(callee, target10)\n"
		~ "\t\t\t\tstep10 : block = {\n"
		~ "\t\t\t\t\tblk : std.meta.entity = std.meta.ir.parent(entity)\n"
		~ "\t\t\t\t\tu64_t : std.meta.entity = std.meta.entity_of(std.numbers.u64)\n"
		~ "\t\t\t\t\tten_val : std.numbers.u64 = 10\n"
		~ "\t\t\t\t\tten_c : std.meta.entity = std.meta.ir.create_constant(blk, entity, u64_t, ten_val)\n"
		~ "\t\t\t\t\tc2r : std.meta.entity = std.meta.entity_of(std.comptime_to_runtime)\n"
		~ "\t\t\t\t\tten_rt : std.meta.entity = std.meta.ir.create_call(blk, entity, u64_t, c2r)\n"
		~ "\t\t\t\t\t_ : std.meta.entity = std.meta.ir.append_argument(ten_rt, ten_c)\n"
		~ "\t\t\t\t\tstd_add : std.meta.entity = std.meta.entity_of(std.integer.add)\n"
		~ "\t\t\t\t\t_ : std.meta.entity = std.meta.ir.replace_callee(entity, std_add)\n"
		~ "\t\t\t\t\t_ : std.meta.entity = std.meta.ir.append_argument(entity, ten_rt)\n"
		~ "\t\t\t\t\t_ : _ = std.block_result(std.nothing)\n"
		~ "\t\t\t\t}\n"
		~ "\t\t\t\tskip10 : block = { _ : _ = std.block_result(std.nothing) ; }\n"
		~ "\t\t\t\t_ : void = std.if(is10, step10, skip10)\n"
		~ "\t\t\t\t_ : _ = std.block_result(std.nothing)\n"
		~ "\t\t\t}\n"
		~ "\t\t\t_ : void = std.if(is20, step20, check10)\n"
		~ "\t\t\t_ : _ = std.block_result(std.nothing)\n"
		~ "\t\t}\n"
		~ "\t\tskip_all : block = { _ : _ = std.block_result(std.nothing) ; }\n"
		~ "\t\t_ : void = std.if(is_c, check_call, skip_all)\n"
		~ "\t\t_ : _ = std.return(std.nothing)\n"
		~ "\t}\n"
		~ "\tpass_name : compiler.byte_pointer = \"lower_dsl\"\n"
		~ "\t_ : (entity: std.meta.entity) -> void = compiler.levels.bind_pass(lower_step, pass_name)\n"
		~ "\tsched : compiler.byte_pointer = \"until_stable(depth_first(lower_dsl))\"\n"
		~ "}\n"
		~ "dsl_level : compiler.level = compiler.levels.make(dsl)\n"
		~ "prog_level : compiler.level = compiler.levels.this_file()\n"
		~ "empty_sched : compiler.byte_pointer = \"\"\n"
		~ "_ : compiler.level = compiler.levels.lower_to(prog_level, dsl_level, dsl.sched)\n"
		~ "_ : compiler.level = compiler.levels.lower_to(dsl_level, std.level, empty_sched)\n"
		~ "run_dsl : (x: std.numbers.u64) -> std.numbers.u64 = {\n"
		~ "\tr : std.numbers.u64 = dsl.add_twenty(x)\n"
		~ "\t_ : _ = std.return(r)\n}\n";
	assert(doir.core.capi.doir_load_source(context, "dsl.doir", dslScript.ptr, dslScript.length) == doir.core.capi.DoirStatus.DOIR_OK, "loads custom tower DSL script");
	argument.as.u64 = 22;
	assert(doir.core.capi.doir_call(context, "run_dsl", &argument, 1, &outVal) == doir.core.capi.DoirStatus.DOIR_OK, "executes custom tower lowered run_dsl");
	assert(outVal.as.u64 == 42, "run_dsl(22) == 42 after custom bind_pass lowering");
	const direct = doir.core.capi.doir_address_of(context, "run_dsl");
	assert(direct !is null, "Full JIT address_of returns native callable entry");
	alias RunDslFn = extern(C) ulong function(ulong) @nogc nothrow;
	auto directFn = cast(RunDslFn) direct;
	assert(directFn(100) == 120, "direct address_of(run_dsl)(100) == 120");

	// 3. Programmatic IR builder (`doir_builder_*`) constructs a function on Full JIT and executes it.
	static import doir.core.capi_builder;
	DoirFullOptions builderOpts;
	doir_full_options_init(&builderOpts);
	doir.core.capi.DoirContext* builderCtx = null;
	assert(doir_full_jit_create(&builderOpts, &builderCtx) == doir.core.capi.DoirStatus.DOIR_OK, "creates Full JIT builder context");
	scope(exit) doir.core.capi.doir_context_destroy(builderCtx);
	immutable root = doir.core.capi_builder.doir_builder_root(builderCtx);
	immutable u64Ty = doir.core.capi_builder.doir_builder_lookup(builderCtx, "std.numbers.u64");
	immutable addFn = doir.core.capi_builder.doir_builder_lookup(builderCtx, "std.integer.add");
	immutable retFn = doir.core.capi_builder.doir_builder_lookup(builderCtx, "std.return");
	assert(root != doir.core.capi_builder.invalidEntityHandle, "builder root created");
	assert(u64Ty != doir.core.capi_builder.invalidEntityHandle, "lookup std.numbers.u64");
	assert(addFn != doir.core.capi_builder.invalidEntityHandle, "lookup std.integer.add");
	assert(retFn != doir.core.capi_builder.invalidEntityHandle, "lookup std.return");
	immutable fnType = doir.core.capi_builder.doir_builder_create_function_type(builderCtx, root, 0, "sum_t", u64Ty);
	immutable paramA = doir.core.capi_builder.doir_builder_create_parameter(builderCtx, fnType, "a", u64Ty);
	immutable paramB = doir.core.capi_builder.doir_builder_create_parameter(builderCtx, fnType, "b", u64Ty);
	immutable sumFn = doir.core.capi_builder.doir_builder_create_function(builderCtx, root, 0, "builder_sum", fnType);
	immutable addCall = doir.core.capi_builder.doir_builder_create_call(builderCtx, sumFn, 0, u64Ty, addFn);
	assert(doir.core.capi_builder.doir_builder_append_argument(builderCtx, addCall, paramA) == addCall, "appends paramA");
	assert(doir.core.capi_builder.doir_builder_append_argument(builderCtx, addCall, paramB) == addCall, "appends paramB");
	immutable retCall = doir.core.capi_builder.doir_builder_create_call(builderCtx, sumFn, 0, u64Ty, retFn);
	assert(doir.core.capi_builder.doir_builder_append_argument(builderCtx, retCall, addCall) == retCall, "appends return value");
	assert(doir.core.capi_builder.doir_builder_finish(builderCtx) == doir.core.capi.DoirStatus.DOIR_OK, "builder_finish succeeds on Full JIT");
	doir.core.capi.DoirValue[2] sumArgs;
	sumArgs[0].kind = doir.core.capi.DoirValueKind.DOIR_VAL_U64;
	sumArgs[0].as.u64 = 19;
	sumArgs[1].kind = doir.core.capi.DoirValueKind.DOIR_VAL_U64;
	sumArgs[1].as.u64 = 23;
	assert(doir.core.capi.doir_call(builderCtx, "builder_sum", sumArgs.ptr, 2, &outVal) == doir.core.capi.DoirStatus.DOIR_OK, "calls builder_sum on Full JIT");
	assert(outVal.as.u64 == 42, "builder_sum(19, 23) == 42");
}
