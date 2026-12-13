/// C99 embedding ABI (`libdoir_core`, matching `include/doir_core.h`, `roadmap.md` Phase 13).
/// Exposes a unified `DoirContext*` (`doir_context_t*`) handle shared across **Mizu JIT** (`doir_mizu_jit_create`), **Core JIT** (`doir_core_jit_create`), and full DOIR's **Full JIT** (`doir_full_jit_create`, via `ContextOps` at offset 0).
/// Zero `.doir` sources are embedded: callers supply disk directories, in-memory prelude strings, precompiled `.bin.doir` buffers, or a VFS `read_file` callback.
///
/// Examples:
/// ---
/// DoirOptions opts;
/// doir_options_init(&opts);
/// assert(opts.struct_size == DoirOptions.sizeof);
/// assert(opts.os_policy == DoirOsPolicy.DOIR_OS_SANDBOXED);
/// ---
module doir.core.capi;

static import diagnose;
static import diagnose.render;
static import doir.core.builders;
static import doir.core.components.ast;
static import doir.core.components.source;
static import doir.core.comptime;
static import doir.core.diagnostics;
static import doir.core.evaluation;
static import doir.core.jit;
static import doir.core.jit_native;
static import doir.core.locations;
static import doir.core.lowering;
static import doir.core.machine;
static import doir.core.modifiers;
static import doir.core.modules;
static import doir.core.parse;
static import doir.core.paste;
static import doir.core.positions;
static import doir.core.semantics;
static import doir.core.std.os;
static import doir.core.strings;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.io;
static import fp.pointer;
static import fp.string;
static import std.typecons;

@nogc nothrow:


// --- C99 ABI enums and structs (matching `include/doir_core.h`) --------------

/// Active JIT execution tier reported by `doir_context_tier`.
enum DoirJitTier : int {
	DOIR_JIT_MIZU = 0, /// Portable Mizu VM + `libffi` closures (`doir_mizu_jit_create`).
	DOIR_JIT_CORE = 1, /// P-Core waterfall + DOIR-source native x86-64 JIT (`doir_core_jit_create`).
	DOIR_JIT_FULL = 2, /// P-Full query compiler + custom towers + incremental re-JIT (`doir_full_jit_create`).
}

/// Status codes returned across the C99 embedding ABI (`doir_status_t`).
enum DoirStatus : int {
	DOIR_OK = 0, /// Operation succeeded.
	DOIR_ERR_INVALID_ARG = 1, /// Null pointer, bad `struct_size`, or invalid parameter value.
	DOIR_ERR_UNSUPPORTED = 2, /// Requested JIT tier, feature, or signature kind is unsupported on this host.
	DOIR_ERR_PARSE = 3, /// Syntax error or malformed `.bin.doir` input.
	DOIR_ERR_SEMANTIC = 4, /// Semantic or type-checking error.
	DOIR_ERR_COMPILE = 5, /// Lowering, register allocation, or code emission failure.
	DOIR_ERR_NOT_FOUND = 6, /// Named function was not found in the active program.
	DOIR_ERR_ARITY_MISMATCH = 7, /// Argument count did not match the DOIR function's signature.
	DOIR_ERR_TYPE_MISMATCH = 8, /// Argument `DoirValue.kind` did not match the DOIR parameter type.
	DOIR_ERR_TRAP = 9, /// Execution trapped (inspect `doir_last_trap`).
	DOIR_ERR_OOM = 10, /// Memory allocation was refused.
	DOIR_ERR_IO = 11, /// Reading a prelude, backend, or source file failed.
}

/// Trap codes reported by `doir_last_trap` (`doir_trap_code_t`).
enum DoirTrapCode : int {
	DOIR_TRAP_NONE = 0, /// No trap occurred.
	DOIR_TRAP_ASSERTION = 1, /// `std.diagnostics.assert` failed.
	DOIR_TRAP_UNDEFINED_OP = 2, /// Undefined arithmetic or shift (`N-Undefined`).
	DOIR_TRAP_SIGNED_OVERFLOW = 3, /// Signed division overflow (`N-Overflow`).
	DOIR_TRAP_MEMORY_FAULT = 4, /// Checked comptime memory fault.
	DOIR_TRAP_OUT_OF_MEMORY = 5, /// Stack or memory limit exceeded.
	DOIR_TRAP_TIMEOUT = 6, /// Cooperative execution timeout exceeded (`IL-Steps`).
	DOIR_TRAP_EXIT_CALLED = 7, /// `std.os.process.exit` trapped during comptime execution.
	DOIR_TRAP_HOOK_FAILED = 8, /// Host callback or hook failed.
	DOIR_TRAP_HOOK_PENDING = 9, /// Host hook returned pending.
	DOIR_TRAP_INVALID_CALL = 10, /// Invalid slot or lazy compilation failure during call.
}

/// Structured trap record returned by `doir_last_trap` (`doir_trap_t`).
extern(C) struct DoirTrap {
	int code = DoirTrapCode.DOIR_TRAP_NONE; /// `DoirTrapCode` value.
	const(char)* message = null; /// Borrowed NUL-terminated message, or null when empty.
	size_t message_len = 0; /// Length of `message` in bytes.
}

/// Tagged scalar kind for `DoirValue` (`doir_value_kind_t`).
enum DoirValueKind : int {
	DOIR_VAL_VOID = 0, /// Void return value.
	DOIR_VAL_U1 = 1, /// 1-bit boolean.
	DOIR_VAL_U8 = 2, /// Unsigned 8-bit integer.
	DOIR_VAL_U16 = 3, /// Unsigned 16-bit integer.
	DOIR_VAL_U32 = 4, /// Unsigned 32-bit integer.
	DOIR_VAL_U64 = 5, /// Unsigned 64-bit integer.
	DOIR_VAL_I8 = 6, /// Signed 8-bit integer.
	DOIR_VAL_I16 = 7, /// Signed 16-bit integer.
	DOIR_VAL_I32 = 8, /// Signed 32-bit integer.
	DOIR_VAL_I64 = 9, /// Signed 64-bit integer.
	DOIR_VAL_F32 = 10, /// IEEE-754 binary32 float.
	DOIR_VAL_F64 = 11, /// IEEE-754 binary64 double.
	DOIR_VAL_PTR = 12, /// Raw pointer.
}

/// Tagged scalar payload union matching `doir_value_t.as`.
extern(C) union DoirValuePayload {
	ubyte u1; /// `DOIR_VAL_U1` value.
	ubyte u8; /// `DOIR_VAL_U8` value.
	ushort u16; /// `DOIR_VAL_U16` value.
	uint u32; /// `DOIR_VAL_U32` value.
	ulong u64; /// `DOIR_VAL_U64` value.
	byte i8; /// `DOIR_VAL_I8` value.
	short i16; /// `DOIR_VAL_I16` value.
	int i32; /// `DOIR_VAL_I32` value.
	long i64; /// `DOIR_VAL_I64` value.
	float f32; /// `DOIR_VAL_F32` value.
	double f64; /// `DOIR_VAL_F64` value.
	void* ptr; /// `DOIR_VAL_PTR` value.
	ulong raw; /// Raw 64-bit representation.
}

/// Tagged scalar value exchanged across `doir_call` and `DoirHostFn` (`doir_value_t`).
extern(C) struct DoirValue {
	int kind = DoirValueKind.DOIR_VAL_VOID; /// `DoirValueKind` discriminator.
	DoirValuePayload as; /// Scalar value union.
}

/// Bitmask constants matching `doir_os_policy_t`.
enum DoirOsPolicy : uint {
	DOIR_OS_DENY_ALL = doir.core.std.os.OsPolicy.denyAll, /// Deny every `std.os.*` family.
	DOIR_OS_ALLOW_HEAP = doir.core.std.os.OsPolicy.allowHeap, /// Permit `std.os.heap.*`.
	DOIR_OS_ALLOW_TIME = doir.core.std.os.OsPolicy.allowTime, /// Permit `std.os.time.*`.
	DOIR_OS_ALLOW_FILES = doir.core.std.os.OsPolicy.allowFiles, /// Permit `std.os.files.*`.
	DOIR_OS_ALLOW_DIRS = doir.core.std.os.OsPolicy.allowDirs, /// Permit `std.os.directories.*`.
	DOIR_OS_ALLOW_PROCESS = doir.core.std.os.OsPolicy.allowProcess, /// Permit `std.os.process.*`.
	DOIR_OS_ALLOW_MEMORY = doir.core.std.os.OsPolicy.allowMemory, /// Permit `std.os.memory.*`.
	DOIR_OS_ALLOW_THREADS = doir.core.std.os.OsPolicy.allowThreads, /// Permit `std.os.threads.*`.
	DOIR_OS_SANDBOXED = doir.core.std.os.OsPolicy.sandboxed, /// Default embedder policy: heap + clocks only.
	DOIR_OS_LIVE = doir.core.std.os.OsPolicy.live, /// Permit every `std.os.*` family.
}

/// Diagnostic severity matching `doir_diag_severity_t`.
enum DoirDiagSeverity : int {
	DOIR_DIAG_ERROR = 0, /// Error diagnostic.
	DOIR_DIAG_WARNING = 1, /// Warning diagnostic.
	DOIR_DIAG_INFO = 2, /// Info or note diagnostic.
}

/// Structured diagnostic record matching `doir_diagnostic_t`.
extern(C) struct DoirDiagnostic {
	int severity = DoirDiagSeverity.DOIR_DIAG_ERROR; /// `DoirDiagSeverity` value.
	const(char)* message = null; /// Borrowed NUL-terminated diagnostic message.
	size_t message_len = 0; /// Byte length of `message`.
	const(char)* hint = null; /// Borrowed NUL-terminated fix hint.
	size_t hint_len = 0; /// Byte length of `hint`.
	const(char)* file = null; /// Borrowed NUL-terminated file path, or null.
	size_t file_len = 0; /// Byte length of `file`.
	size_t line = 0; /// 1-based line number, or 0 if unlocated.
	size_t column = 0; /// 1-based column number, or 0 if unlocated.
}

/// Callback releasing a buffer returned by `DoirReadFileFn`.
alias DoirReleaseFileFn = extern(C) void function(void* userdata, const(char)* data, size_t size) @nogc nothrow;

/// Virtual filesystem file-reader callback matching `doir_read_file_fn`.
alias DoirReadFileFn = extern(C) bool function(
	void* userdata,
	const(char)* path,
	size_t path_len,
	const(char)** out_data,
	size_t* out_len,
	DoirReleaseFileFn* out_release,
) @nogc nothrow;

/// Generic stateful C callback registered via `doir_register_host_fn` (`doir_host_fn_t`).
alias DoirHostFn = extern(C) int function(
	void* userdata,
	const(DoirValue)* arguments,
	size_t arg_count,
	DoirValue* out_result,
	const(char)** out_error_msg,
	size_t* out_error_len,
) @nogc nothrow;

/// Creation options struct matching `doir_options_t`.
extern(C) struct DoirOptions {
	size_t struct_size = DoirOptions.sizeof; /// Must equal `DoirOptions.sizeof` (or 0).
	const(char)* prelude_dir = null; /// Optional directory holding `reference/compiler.doir`, `std/standard.doir`, `std/standard.os.doir`.
	const(char)* backend_dir = null; /// Optional directory holding `reference/backends.comptime_x64.doir` (defaults to `prelude_dir`).
	const(char)* compiler_source = null; /// Optional in-memory `compiler.doir` source.
	size_t compiler_source_len = 0; /// Length of `compiler_source`.
	const(char)* std_source = null; /// Optional in-memory `standard.doir` source.
	size_t std_source_len = 0; /// Length of `std_source`.
	const(char)* std_os_source = null; /// Optional in-memory `standard.os.doir` source.
	size_t std_os_source_len = 0; /// Length of `std_os_source`.
	const(ubyte)* std_bin_bytes = null; /// Optional precompiled `std` `.bin.doir` snapshot for warm startup.
	size_t std_bin_len = 0; /// Byte length of `std_bin_bytes`.
	const(ubyte)* backend_bin_bytes = null; /// Optional precompiled `x64_comptime_jit` `.bin.doir` snapshot for warm Core JIT startup.
	size_t backend_bin_len = 0; /// Byte length of `backend_bin_bytes`.
	DoirReadFileFn read_file = null; /// Optional VFS file reader callback.
	void* read_file_userdata = null; /// Opaque pointer forwarded to `read_file`.
	ulong timeout_ns = 0; /// Cooperative per-call execution timeout in nanoseconds (`0` disables).
	uint os_policy = DoirOsPolicy.DOIR_OS_SANDBOXED; /// `DoirOsPolicy` bitmask when `os_policy_set` is true.
	bool os_policy_set = false; /// True to apply `os_policy` instead of `DOIR_OS_SANDBOXED`.
	bool allow_mizu_fallback = false; /// True to fall back to Mizu JIT if Core JIT is unavailable.
	bool disable_lowering_provenance = false; /// True to drop lowering provenance immediately after JIT encoding.
}

/// Dispatch vtable stored at offset 0 of every `DoirContext` implementation (`CoreContext` in `libdoir_core`, `FullContext` in `libdoir`).
struct ContextOps {
	void function(DoirContext* context) @nogc nothrow destroy; /// Frees `context`.
	int function(const(DoirContext)* context) @nogc nothrow tier; /// Returns `DoirJitTier`.
	const(char)* function(const(DoirContext)* context) @nogc nothrow backendName; /// Returns NUL-terminated active backend name.
	int function(DoirContext* context, const(char)[] name, DoirHostFn callback, void* userdata) @nogc nothrow registerHostFn; /// Registers a generic C callback.
	int function(DoirContext* context, const(char)[] name, void* nativeEntry) @nogc nothrow registerNativeFn; /// Registers a raw `extern(C)` function pointer.
	int function(DoirContext* context, const(char)[] virtualPath, const(char)[] source) @nogc nothrow loadSource; /// Parses and checks in-memory DOIR source.
	int function(DoirContext* context, const(char)[] path) @nogc nothrow loadFile; /// Reads, parses, and checks a DOIR file.
	int function(DoirContext* context) @nogc nothrow compileAll; /// Compiles all top-level functions.
	int function(DoirContext* context, const(char)[] name) @nogc nothrow compileFunction; /// Compiles one named top-level function.
	bool function(const(DoirContext)* context, const(char)[] name) @nogc nothrow hasFunction; /// Checks whether a top-level function exists.
	int function(DoirContext* context, DoirValue* outResult) @nogc nothrow runProgram; /// Runs top-level program statements (`L-Entry`).
	int function(DoirContext* context, const(char)[] name, const(DoirValue)* arguments, size_t argCount, DoirValue* outResult) @nogc nothrow call; /// Calls a named DOIR function with tagged values.
	int function(DoirContext* context, const(char)[] name, const(ulong)* rawArgs, size_t argCount, ulong* outRawResult) @nogc nothrow callRaw; /// Calls a named DOIR function with raw 64-bit slots.
	void* function(DoirContext* context, const(char)[] name) @nogc nothrow addressOf; /// Returns a trap-safe C-callable function pointer.
	int function(DoirContext* context, ulong timeoutNs) @nogc nothrow setTimeoutNs; /// Updates cooperative timeout.
	int function(DoirContext* context, uint osPolicy) @nogc nothrow setOsPolicy; /// Updates `std.os` sandbox bitmask.
	DoirTrap function(const(DoirContext)* context) @nogc nothrow lastTrap; /// Returns the last execution trap.
	void function(DoirContext* context) @nogc nothrow clearTrap; /// Clears the last execution trap.
	size_t function(const(DoirContext)* context) @nogc nothrow diagnosticCount; /// Returns cached diagnostic count.
	int function(const(DoirContext)* context, size_t index, DoirDiagnostic* outDiag) @nogc nothrow diagnosticAt; /// Reads one cached diagnostic.
	char* function(const(DoirContext)* context, diagnose.render.ColorMode colorMode) @nogc nothrow diagnosticsText; /// Renders Ariadne diagnostic report.
	int function(DoirContext* context, ubyte** outBytes, size_t* outLen) @nogc nothrow exportStdBin; /// Exports warm `std` `.bin.doir` bytes.
	int function(DoirContext* context, ubyte** outBytes, size_t* outLen) @nogc nothrow exportBackendBin; /// Exports warm `x64_comptime_jit` `.bin.doir` bytes.
	doir.core.evaluation.Evaluation* function(DoirContext* context) @nogc nothrow builderEvaluation; /// Returns the active `Evaluation*` for `doir_builder_*`.
	ecrs.registry.EntityId function(DoirContext* context) @nogc nothrow builderRoot; /// Returns or creates the active program root block for `doir_builder_*`.
	int function(DoirContext* context) @nogc nothrow builderFinish; /// Evaluates programmatically constructed IR and refreshes JIT slots.
}

/// Opaque C handle prefix embedded at offset 0 by every concrete DOIR context implementation (`doir_context_t`).
extern(C) struct DoirContext {
	const(ContextOps)* ops = null; /// Active dispatch vtable.
}


// --- shared value and trap helpers (reused by `doir.capi`) -------------------

/// Converts a `doir.core.jit.TrapCode` into its C99 `DoirTrapCode` value.
///
/// Params:
///   code = Internal JIT trap code.
///
/// Returns: Matching `DoirTrapCode` integer.
///
/// Examples:
/// ---
/// static import doir.core.jit;
/// assert(toCTrapCode(doir.core.jit.TrapCode.timeout) == DoirTrapCode.DOIR_TRAP_TIMEOUT);
/// ---
int toCTrapCode(doir.core.jit.TrapCode code) {
	final switch (code) {
		case doir.core.jit.TrapCode.none: return DoirTrapCode.DOIR_TRAP_NONE;
		case doir.core.jit.TrapCode.assertion: return DoirTrapCode.DOIR_TRAP_ASSERTION;
		case doir.core.jit.TrapCode.undefinedOperation: return DoirTrapCode.DOIR_TRAP_UNDEFINED_OP;
		case doir.core.jit.TrapCode.signedOverflow: return DoirTrapCode.DOIR_TRAP_SIGNED_OVERFLOW;
		case doir.core.jit.TrapCode.memoryFault: return DoirTrapCode.DOIR_TRAP_MEMORY_FAULT;
		case doir.core.jit.TrapCode.outOfMemory: return DoirTrapCode.DOIR_TRAP_OUT_OF_MEMORY;
		case doir.core.jit.TrapCode.timeout: return DoirTrapCode.DOIR_TRAP_TIMEOUT;
		case doir.core.jit.TrapCode.exitCalled: return DoirTrapCode.DOIR_TRAP_EXIT_CALLED;
		case doir.core.jit.TrapCode.hookFailed: return DoirTrapCode.DOIR_TRAP_HOOK_FAILED;
		case doir.core.jit.TrapCode.hookPending: return DoirTrapCode.DOIR_TRAP_HOOK_PENDING;
		case doir.core.jit.TrapCode.invalidCall: return DoirTrapCode.DOIR_TRAP_INVALID_CALL;
	}
}

/// Converts raw 64-bit JIT return bits into a tagged `DoirValue` of `kind`.
///
/// Params:
///   kind = Expected scalar value kind.
///   bits = Raw 64-bit bit pattern returned by the JIT.
///
/// Returns: Populated `DoirValue`.
///
/// Examples:
/// ---
/// static import doir.core.jit;
/// const value = bitsToDoirValue(doir.core.jit.ValueKind.u64, 42);
/// assert(value.kind == DoirValueKind.DOIR_VAL_U64);
/// assert(value.as.u64 == 42);
/// ---
DoirValue bitsToDoirValue(doir.core.jit.ValueKind kind, ulong bits) @trusted {
	DoirValue value;
	value.as.raw = 0;
	final switch (kind) {
		case doir.core.jit.ValueKind.void_, doir.core.jit.ValueKind.unsupported:
			value.kind = DoirValueKind.DOIR_VAL_VOID;
			return value;
		case doir.core.jit.ValueKind.u1:
			value.kind = DoirValueKind.DOIR_VAL_U1;
			value.as.u1 = cast(ubyte) (bits & 1UL);
			return value;
		case doir.core.jit.ValueKind.u8:
			value.kind = DoirValueKind.DOIR_VAL_U8;
			value.as.u8 = cast(ubyte) bits;
			return value;
		case doir.core.jit.ValueKind.u16:
			value.kind = DoirValueKind.DOIR_VAL_U16;
			value.as.u16 = cast(ushort) bits;
			return value;
		case doir.core.jit.ValueKind.u32:
			value.kind = DoirValueKind.DOIR_VAL_U32;
			value.as.u32 = cast(uint) bits;
			return value;
		case doir.core.jit.ValueKind.u64:
			value.kind = DoirValueKind.DOIR_VAL_U64;
			value.as.u64 = bits;
			return value;
		case doir.core.jit.ValueKind.i8:
			value.kind = DoirValueKind.DOIR_VAL_I8;
			value.as.i8 = cast(byte) bits;
			return value;
		case doir.core.jit.ValueKind.i16:
			value.kind = DoirValueKind.DOIR_VAL_I16;
			value.as.i16 = cast(short) bits;
			return value;
		case doir.core.jit.ValueKind.i32:
			value.kind = DoirValueKind.DOIR_VAL_I32;
			value.as.i32 = cast(int) bits;
			return value;
		case doir.core.jit.ValueKind.i64:
			value.kind = DoirValueKind.DOIR_VAL_I64;
			value.as.i64 = cast(long) bits;
			return value;
		case doir.core.jit.ValueKind.f32:
			value.kind = DoirValueKind.DOIR_VAL_F32;
			uint raw32 = cast(uint) bits;
			value.as.f32 = *cast(float*) &raw32;
			return value;
		case doir.core.jit.ValueKind.f64:
			value.kind = DoirValueKind.DOIR_VAL_F64;
			value.as.f64 = *cast(double*) &bits;
			return value;
		case doir.core.jit.ValueKind.pointer:
			value.kind = DoirValueKind.DOIR_VAL_PTR;
			value.as.ptr = cast(void*) cast(size_t) bits;
			return value;
	}
}

/// Packs a tagged `DoirValue` into raw 64-bit JIT argument/return bits after verifying its kind matches `expected`.
///
/// Params:
///   expected = Expected scalar `ValueKind`.
///   value = Caller-supplied tagged value.
///   bits = Receives the packed 64-bit bit pattern.
///
/// Returns: `true` if `value.kind` matched `expected`, `false` on type mismatch.
///
/// Examples:
/// ---
/// static import doir.core.jit;
/// DoirValue value;
/// value.kind = DoirValueKind.DOIR_VAL_I32;
/// value.as.i32 = -5;
/// ulong bits;
/// bits = 0;
/// assert(doirValueToBits(doir.core.jit.ValueKind.i32, value, bits));
/// assert(cast(int) bits == -5);
/// ---
bool doirValueToBits(doir.core.jit.ValueKind expected, ref const DoirValue value, ref ulong bits) @trusted {
	bits = 0;
	if (expected == doir.core.jit.ValueKind.void_)
		return value.kind == DoirValueKind.DOIR_VAL_VOID;
	if (expected == doir.core.jit.ValueKind.unsupported || value.kind != cast(int) expected)
		return false;
	final switch (expected) {
		case doir.core.jit.ValueKind.void_, doir.core.jit.ValueKind.unsupported:
			return false;
		case doir.core.jit.ValueKind.u1:
			bits = value.as.u1 & 1UL;
			return true;
		case doir.core.jit.ValueKind.u8:
			bits = value.as.u8;
			return true;
		case doir.core.jit.ValueKind.u16:
			bits = value.as.u16;
			return true;
		case doir.core.jit.ValueKind.u32:
			bits = value.as.u32;
			return true;
		case doir.core.jit.ValueKind.u64:
			bits = value.as.u64;
			return true;
		case doir.core.jit.ValueKind.i8:
			bits = cast(ulong) cast(long) value.as.i8;
			return true;
		case doir.core.jit.ValueKind.i16:
			bits = cast(ulong) cast(long) value.as.i16;
			return true;
		case doir.core.jit.ValueKind.i32:
			bits = cast(ulong) cast(long) value.as.i32;
			return true;
		case doir.core.jit.ValueKind.i64:
			bits = cast(ulong) value.as.i64;
			return true;
		case doir.core.jit.ValueKind.f32:
			bits = *cast(const(uint)*) &value.as.f32;
			return true;
		case doir.core.jit.ValueKind.f64:
			bits = *cast(const(ulong)*) &value.as.f64;
			return true;
		case doir.core.jit.ValueKind.pointer:
			bits = cast(ulong) cast(size_t) value.as.ptr;
			return true;
	}
}

/// Heap-allocated bridge record forwarding a `doir.core.jit.HostExternalCallback` call to a C `DoirHostFn`.
struct HostFnBinding {
	fp.string.String name; /// Registered prototype name; owned.
	DoirHostFn callback = null; /// C callback pointer.
	void* userdata = null; /// Opaque C userdata.
}

/// Trampoline implementing `doir.core.jit.HostExternalCallback` on top of a `HostFnBinding*` (shared by `CoreContext` and `FullContext`).
///
/// Params:
///   rawBinding = `HostFnBinding*` pointer.
///   argBits = Packed argument bit patterns.
///   argKinds = Scalar kind of each argument.
///   argCount = Number of arguments.
///   returnKind = Expected return `ValueKind`.
///   resultBits = Output raw return bits.
///   outTrap = Output trap code on error.
///   outTrapMessage = Output error message pointer on error.
///   outTrapMessageLen = Output error message length on error.
///
/// Returns: `true` if the C callback returned `DOIR_OK` with a valid result kind.
///
/// Examples:
/// ---
/// static import doir.core.jit;
/// ulong resultBits;
/// resultBits = 0;
/// doir.core.jit.TrapCode trap;
/// trap = doir.core.jit.TrapCode.none;
/// const(char)* errorText;
/// errorText = null;
/// size_t errorSize;
/// errorSize = 0;
/// assert(!hostExternalTrampoline(null, null, null, 0, doir.core.jit.ValueKind.void_, &resultBits, &trap, &errorText, &errorSize));
/// ---
extern(C) bool hostExternalTrampoline(
	void* rawBinding,
	const(ulong)* argBits,
	const(doir.core.jit.ValueKind)* argKinds,
	size_t argCount,
	doir.core.jit.ValueKind returnKind,
	ulong* resultBits,
	doir.core.jit.TrapCode* outTrap,
	const(char)** outTrapMessage,
	size_t* outTrapMessageLen,
) @trusted {
	auto binding = cast(HostFnBinding*) rawBinding;
	if (binding is null || binding.callback is null || argCount > doir.core.lowering.maxArguments) {
		if (outTrap !is null) *outTrap = doir.core.jit.TrapCode.hookFailed;
		return false;
	}
	DoirValue[doir.core.lowering.maxArguments] cArgs;
	foreach (i; 0 .. argCount)
		cArgs[i] = bitsToDoirValue(argKinds[i], argBits[i]);
	DoirValue cResult;
	cResult.kind = returnKind == doir.core.jit.ValueKind.unsupported ? DoirValueKind.DOIR_VAL_VOID : cast(int) returnKind;
	cResult.as.raw = 0;
	const(char)* errorMessage = null;
	size_t errorSize = 0;
	immutable status = binding.callback(binding.userdata, argCount == 0 ? null : cArgs.ptr, argCount, &cResult, &errorMessage, &errorSize);
	if (status != DoirStatus.DOIR_OK) {
		if (outTrap !is null) *outTrap = doir.core.jit.TrapCode.hookFailed;
		if (outTrapMessage !is null) *outTrapMessage = errorMessage;
		if (outTrapMessageLen !is null) {
			if (errorMessage is null) *outTrapMessageLen = 0;
			else *outTrapMessageLen = errorSize != 0 ? errorSize : fp.string.slice(errorMessage).length;
		}
		return false;
	}
	ulong packed;
	packed = 0;
	if (!doirValueToBits(returnKind, cResult, packed)) {
		if (outTrap !is null) *outTrap = doir.core.jit.TrapCode.hookFailed;
		static immutable char[32] mismatch = "host callback result type error\0";
		if (outTrapMessage !is null) *outTrapMessage = mismatch.ptr;
		if (outTrapMessageLen !is null) *outTrapMessageLen = 31;
		return false;
	}
	if (resultBits !is null) *resultBits = packed;
	return true;
}

/// Allocates a C-owned NUL-terminated copy of `text` via `fp.pointer.allocator` (caller frees with `doir_free_string`).
///
/// Params:
///   text = UTF-8 text slice to copy.
///
/// Returns: Heap-allocated NUL-terminated string, or null on allocation refusal.
///
/// Examples:
/// ---
/// char* copy = allocCString("hi");
/// assert(copy !is null);
/// assert(copy[0] == 'h');
/// assert(copy[1] == 'i');
/// assert(copy[2] == '\0');
/// doir_free_string(copy);
/// ---
char* allocCString(const(char)[] text) @trusted {
	auto raw = cast(char*) fp.pointer.allocator(null, text.length + 1);
	if (raw is null) return null;
	foreach (i, character; text) raw[i] = character;
	raw[text.length] = '\0';
	return raw;
}

/// Allocates a C-owned byte buffer copy of `bytes` via `fp.pointer.allocator` (caller frees with `doir_free_bytes`).
///
/// Params:
///   bytes = Byte slice to copy.
///   outBytes = Receives allocated pointer.
///   outLen = Receives byte length.
///
/// Returns: `DoirStatus.DOIR_OK` or `DoirStatus.DOIR_ERR_OOM`.
///
/// Examples:
/// ---
/// static immutable ubyte[2] sample = [1, 2];
/// ubyte* ptr;
/// ptr = null;
/// size_t size;
/// size = 0;
/// assert(allocCBytes(sample[], &ptr, &size) == DoirStatus.DOIR_OK);
/// assert(size == 2);
/// doir_free_bytes(ptr);
/// ---
int allocCBytes(const(ubyte)[] bytes, ubyte** outBytes, size_t* outLen) @trusted {
	if (outBytes is null || outLen is null) return DoirStatus.DOIR_ERR_INVALID_ARG;
	*outBytes = null;
	*outLen = 0;
	auto raw = cast(ubyte*) fp.pointer.allocator(null, bytes.length == 0 ? 1 : bytes.length);
	if (raw is null) return DoirStatus.DOIR_ERR_OOM;
	foreach (i, value; bytes) raw[i] = value;
	*outBytes = raw;
	*outLen = bytes.length;
	return DoirStatus.DOIR_OK;
}

/// Cached owned diagnostic entry used by `CoreContext` and `FullContext` to return stable C strings from `doir_diagnostic_at`.
struct CachedDiagnostic {
	int severity = DoirDiagSeverity.DOIR_DIAG_ERROR; /// `DoirDiagSeverity`.
	fp.string.String message; /// Owned NUL-terminated message.
	fp.string.String hint; /// Owned NUL-terminated fix hint.
	fp.string.String file; /// Owned NUL-terminated file path.
	size_t line = 0; /// 1-based line number.
	size_t column = 0; /// 1-based column number.
}

/// Releases all owned strings inside `items` and frees the array.
///
/// Params:
///   items = Cached diagnostic array to release.
///
/// Examples:
/// ---
/// static import fp.dynarray;
/// fp.dynarray.DynamicArray!CachedDiagnostic list;
/// freeCachedDiagnostics(list);
/// assert(list.isNull);
/// ---
void freeCachedDiagnostics(ref fp.dynarray.DynamicArray!CachedDiagnostic items) {
	foreach (ref item; fp.dynarray.slice(items)) {
		fp.string.free(item.message);
		fp.string.free(item.hint);
		fp.string.free(item.file);
	}
	fp.dynarray.free(items);
}

/// Populates `items` from all syntax errors and semantic diagnostics recorded in `evaluation`.
///
/// Params:
///   evaluation = Core evaluation whose files and diagnostics are read.
///   items = Destination cached diagnostic array (cleared first).
///
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import fp.dynarray;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// fp.dynarray.DynamicArray!CachedDiagnostic items;
/// scope(exit) freeCachedDiagnostics(items);
/// collectEvaluationDiagnostics(evaluation, items);
/// assert(fp.dynarray.size(items) == 0);
/// ---
void collectEvaluationDiagnostics(ref const doir.core.evaluation.Evaluation evaluation, ref fp.dynarray.DynamicArray!CachedDiagnostic items) {
	freeCachedDiagnostics(items);
	if (evaluation.store is null) return;
	foreach (ref file; fp.dynarray.slice(evaluation.files))
		collectFileSyntaxErrors(*evaluation.store, file, items);
	foreach (ref diagnostic; fp.dynarray.slice(evaluation.diagnostics))
		appendEvaluationDiagnostic(evaluation, diagnostic, items);
}

/// Renders all syntax errors and semantic diagnostics in `evaluation` as an Ariadne report via `libdiagnose`.
///
/// Params:
///   evaluation = Core evaluation owning files and diagnostics.
///   colorMode = ANSI color or plain-text mode.
///
/// Returns: Heap-allocated NUL-terminated report string (free with `doir_free_string`), or null on allocation refusal.
///
/// Examples:
/// ---
/// static import diagnose.render;
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// char* text = renderEvaluationDiagnostics(evaluation, diagnose.render.ColorMode.plain);
/// assert(text !is null);
/// doir_free_string(text);
/// ---
char* renderEvaluationDiagnostics(ref const doir.core.evaluation.Evaluation evaluation, diagnose.render.ColorMode colorMode) {
	diagnose.Manager manager;
	scope(exit) diagnose.free(manager);
	if (evaluation.store !is null) {
		foreach (ref file; fp.dynarray.slice(evaluation.files))
			if (!diagnose.addSource(manager, fp.string.slice(file.path), fp.string.slice(file.text)))
				return null;
		foreach (ref file; fp.dynarray.slice(evaluation.files))
			if (!pushFileSyntaxErrors(*evaluation.store, file, manager))
				return null;
		foreach (ref diagnostic; fp.dynarray.slice(evaluation.diagnostics))
			if (!pushEvaluationDiagnostic(evaluation, diagnostic, manager))
				return null;
	}
	immutable config = diagnose.render.RenderConfig(4, colorMode, diagnose.render.CharSet.unicode);
	auto rendered = diagnose.render.render(manager, config);
	if (rendered.isNull) return null;
	scope(exit) fp.string.free(rendered.get);
	return allocCString(fp.string.slice(rendered.get));
}


// --- exported C99 entry points (`include/doir_core.h`) -----------------------

/// Initializes `opts` to safe defaults (`struct_size`, `DOIR_OS_SANDBOXED`).
///
/// Params:
///   opts = Options struct to initialize.
///
/// Examples:
/// ---
/// DoirOptions opts;
/// doir_options_init(&opts);
/// assert(opts.struct_size == DoirOptions.sizeof);
/// ---
export extern(C) void doir_options_init(DoirOptions* opts) @trusted {
	if (opts is null) return;
	*opts = DoirOptions.init;
	opts.struct_size = DoirOptions.sizeof;
	opts.os_policy = DoirOsPolicy.DOIR_OS_SANDBOXED;
}

// wrapper: exported C99 ABI symbol for doir_core_jit_supported
/// Reports whether **Core JIT** (DOIR-source native x86-64 JIT) is supported on this host.
///
/// Returns: `true` on supported native x86-64 hosts, `false` on WASI or unsupported architectures.
///
/// Examples:
/// ---
/// cast(void) doir_core_jit_supported();
/// ---
export extern(C) bool doir_core_jit_supported() {
	return doir.core.jit_native.supported;
}

// wrapper: exported C99 ABI constructor for Mizu JIT
/// Creates a **Mizu JIT** embedding context (`P-Core` waterfall + baked-in portable Mizu VM + `libffi` closures).
///
/// Params:
///   opts = Creation options (must supply prelude via disk, in-memory source, `.bin.doir`, or VFS).
///   out_context = Receives the new `DoirContext*` on `DOIR_OK`.
///
/// Returns: `DoirStatus` result code.
///
/// Examples:
/// ---
/// DoirContext* context;
/// context = null;
/// assert(doir_mizu_jit_create(null, &context) != DoirStatus.DOIR_OK);
/// ---
export extern(C) int doir_mizu_jit_create(const(DoirOptions)* opts, DoirContext** out_context) @trusted {
	return createCoreContext(DoirJitTier.DOIR_JIT_MIZU, opts, out_context);
}

// wrapper: exported C99 ABI constructor for Core JIT
/// Creates a **Core JIT** embedding context (`P-Core` waterfall + DOIR-source native x86-64 JIT, or Mizu fallback when `allow_mizu_fallback` is true).
///
/// Params:
///   opts = Creation options.
///   out_context = Receives the new `DoirContext*` on `DOIR_OK`.
///
/// Returns: `DoirStatus` result code.
///
/// Examples:
/// ---
/// DoirContext* context;
/// context = null;
/// assert(doir_core_jit_create(null, &context) != DoirStatus.DOIR_OK);
/// ---
export extern(C) int doir_core_jit_create(const(DoirOptions)* opts, DoirContext** out_context) @trusted {
	return createCoreContext(DoirJitTier.DOIR_JIT_CORE, opts, out_context);
}

/// Destroys a context created by `doir_mizu_jit_create`, `doir_core_jit_create`, or `doir_full_jit_create`.
///
/// Params:
///   context = Context to destroy (safe when null).
///
/// Examples:
/// ---
/// doir_context_destroy(null);
/// ---
export extern(C) void doir_context_destroy(DoirContext* context) @trusted {
	if (context !is null && context.ops !is null && context.ops.destroy !is null)
		context.ops.destroy(context);
}

/// Returns the active `DoirJitTier` of `context`.
///
/// Params:
///   context = Active context.
///
/// Returns: `DoirJitTier` integer.
///
/// Examples:
/// ---
/// assert(doir_context_tier(null) == DoirJitTier.DOIR_JIT_MIZU);
/// ---
export extern(C) int doir_context_tier(const(DoirContext)* context) @trusted {
	if (context is null || context.ops is null || context.ops.tier is null) return DoirJitTier.DOIR_JIT_MIZU;
	return context.ops.tier(context);
}

/// Returns the NUL-terminated active backend name of `context` (`"mizu"` or `"x64"`).
///
/// Params:
///   context = Active context.
///
/// Returns: Static NUL-terminated backend name string.
///
/// Examples:
/// ---
/// assert(doir_context_backend_name(null)[0] == '\0');
/// ---
export extern(C) const(char)* doir_context_backend_name(const(DoirContext)* context) @trusted {
	static immutable char[1] empty = "\0";
	if (context is null || context.ops is null || context.ops.backendName is null) return empty.ptr;
	return context.ops.backendName(context);
}

/// Registers a generic stateful C callback `callback` for bodyless DOIR prototype `name`.
///
/// Params:
///   context = Active context.
///   name = NUL-terminated prototype name or `SymbolName`.
///   callback = C callback pointer.
///   userdata = Opaque pointer forwarded to `callback`.
///
/// Returns: `DoirStatus` result code.
///
/// Examples:
/// ---
/// assert(doir_register_host_fn(null, "f", null, null) == DoirStatus.DOIR_ERR_INVALID_ARG);
/// ---
export extern(C) int doir_register_host_fn(DoirContext* context, const(char)* name, DoirHostFn callback, void* userdata) @trusted {
	if (context is null || context.ops is null || context.ops.registerHostFn is null || name is null || callback is null)
		return DoirStatus.DOIR_ERR_INVALID_ARG;
	const nameSlice = fp.string.slice(name);
	if (nameSlice.length == 0) return DoirStatus.DOIR_ERR_INVALID_ARG;
	return context.ops.registerHostFn(context, nameSlice, callback, userdata);
}

/// Registers a raw `extern(C)` native function pointer `native_entry` for bodyless DOIR prototype `name`.
///
/// Params:
///   context = Active context.
///   name = NUL-terminated prototype name or `SymbolName`.
///   native_entry = Directly callable C function pointer matching the DOIR prototype.
///
/// Returns: `DoirStatus` result code.
///
/// Examples:
/// ---
/// assert(doir_register_native_fn(null, "f", null) == DoirStatus.DOIR_ERR_INVALID_ARG);
/// ---
export extern(C) int doir_register_native_fn(DoirContext* context, const(char)* name, void* native_entry) @trusted {
	if (context is null || context.ops is null || context.ops.registerNativeFn is null || name is null || native_entry is null)
		return DoirStatus.DOIR_ERR_INVALID_ARG;
	const nameSlice = fp.string.slice(name);
	if (nameSlice.length == 0) return DoirStatus.DOIR_ERR_INVALID_ARG;
	return context.ops.registerNativeFn(context, nameSlice, native_entry);
}

/// Parses and type-checks in-memory DOIR source `source` under `virtual_path`.
///
/// Params:
///   context = Active context.
///   virtual_path = NUL-terminated display/import path.
///   source = Source text pointer.
///   source_len = Source byte length (if 0 and `source` is NUL-terminated, length is measured via `fp.string.slice`).
///
/// Returns: `DoirStatus` result code.
///
/// Examples:
/// ---
/// assert(doir_load_source(null, "a.doir", null, 0) == DoirStatus.DOIR_ERR_INVALID_ARG);
/// ---
export extern(C) int doir_load_source(DoirContext* context, const(char)* virtual_path, const(char)* source, size_t source_len) @trusted {
	if (context is null || context.ops is null || context.ops.loadSource is null || source is null)
		return DoirStatus.DOIR_ERR_INVALID_ARG;
	immutable hasPath = virtual_path !is null && virtual_path[0] != '\0';
	const pathSlice = hasPath ? fp.string.slice(virtual_path) : "<memory>";
	const textSlice = source_len != 0 ? source[0 .. source_len] : fp.string.slice(source);
	return context.ops.loadSource(context, pathSlice, textSlice);
}

/// Reads, parses, and type-checks the DOIR file at `path`.
///
/// Params:
///   context = Active context.
///   path = NUL-terminated file path.
///
/// Returns: `DoirStatus` result code.
///
/// Examples:
/// ---
/// assert(doir_load_file(null, "a.doir") == DoirStatus.DOIR_ERR_INVALID_ARG);
/// ---
export extern(C) int doir_load_file(DoirContext* context, const(char)* path) @trusted {
	if (context is null || context.ops is null || context.ops.loadFile is null || path is null || path[0] == '\0')
		return DoirStatus.DOIR_ERR_INVALID_ARG;
	return context.ops.loadFile(context, fp.string.slice(path));
}

/// Eagerly compiles every defined top-level function in `context`.
///
/// Params:
///   context = Active context.
///
/// Returns: `DoirStatus` result code.
///
/// Examples:
/// ---
/// assert(doir_compile_all(null) == DoirStatus.DOIR_ERR_INVALID_ARG);
/// ---
export extern(C) int doir_compile_all(DoirContext* context) @trusted {
	if (context is null || context.ops is null || context.ops.compileAll is null)
		return DoirStatus.DOIR_ERR_INVALID_ARG;
	return context.ops.compileAll(context);
}

/// Eagerly compiles the named top-level function `name` in `context`.
///
/// Params:
///   context = Active context.
///   name = NUL-terminated function name.
///
/// Returns: `DoirStatus` result code.
///
/// Examples:
/// ---
/// assert(doir_compile_function(null, "f") == DoirStatus.DOIR_ERR_INVALID_ARG);
/// ---
export extern(C) int doir_compile_function(DoirContext* context, const(char)* name) @trusted {
	if (context is null || context.ops is null || context.ops.compileFunction is null || name is null || name[0] == '\0')
		return DoirStatus.DOIR_ERR_INVALID_ARG;
	return context.ops.compileFunction(context, fp.string.slice(name));
}

/// Reports whether a top-level function named `name` exists in the active program of `context`.
///
/// Params:
///   context = Active context.
///   name = NUL-terminated function name.
///
/// Returns: `true` if present, `false` otherwise.
///
/// Examples:
/// ---
/// assert(!doir_has_function(null, "f"));
/// ---
export extern(C) bool doir_has_function(const(DoirContext)* context, const(char)* name) @trusted {
	if (context is null || context.ops is null || context.ops.hasFunction is null || name is null || name[0] == '\0')
		return false;
	return context.ops.hasFunction(context, fp.string.slice(name));
}

/// Runs top-level runtime statements of the active program (`L-Entry`).
///
/// Params:
///   context = Active context.
///   out_result = Optional return value pointer (receives `DOIR_VAL_VOID`).
///
/// Returns: `DoirStatus` result code.
///
/// Examples:
/// ---
/// assert(doir_run_program(null, null) == DoirStatus.DOIR_ERR_INVALID_ARG);
/// ---
export extern(C) int doir_run_program(DoirContext* context, DoirValue* out_result) @trusted {
	if (context is null || context.ops is null || context.ops.runProgram is null)
		return DoirStatus.DOIR_ERR_INVALID_ARG;
	return context.ops.runProgram(context, out_result);
}

/// Invokes top-level DOIR function `name` with tagged scalar `arguments`, validating arity and every argument kind.
///
/// Params:
///   context = Active context.
///   name = NUL-terminated function name.
///   arguments = Array of `arg_count` tagged values (may be null when `arg_count == 0`).
///   arg_count = Argument count.
///   out_result = Optional output value pointer.
///
/// Returns: `DoirStatus` result code.
///
/// Examples:
/// ---
/// assert(doir_call(null, "f", null, 0, null) == DoirStatus.DOIR_ERR_INVALID_ARG);
/// ---
export extern(C) int doir_call(DoirContext* context, const(char)* name, const(DoirValue)* arguments, size_t arg_count, DoirValue* out_result) @trusted {
	if (context is null || context.ops is null || context.ops.call is null || name is null || name[0] == '\0')
		return DoirStatus.DOIR_ERR_INVALID_ARG;
	if (arg_count != 0 && arguments is null) return DoirStatus.DOIR_ERR_INVALID_ARG;
	return context.ops.call(context, fp.string.slice(name), arguments, arg_count, out_result);
}

/// Zero-overhead raw 64-bit invocation of top-level DOIR function `name`.
///
/// Params:
///   context = Active context.
///   name = NUL-terminated function name.
///   raw_args = Array of `arg_count` 64-bit bit patterns.
///   arg_count = Argument count.
///   out_raw_result = Optional output 64-bit bit pattern pointer.
///
/// Returns: `DoirStatus` result code.
///
/// Examples:
/// ---
/// assert(doir_call_raw(null, "f", null, 0, null) == DoirStatus.DOIR_ERR_INVALID_ARG);
/// ---
export extern(C) int doir_call_raw(DoirContext* context, const(char)* name, const(ulong)* raw_args, size_t arg_count, ulong* out_raw_result) @trusted {
	if (context is null || context.ops is null || context.ops.callRaw is null || name is null || name[0] == '\0')
		return DoirStatus.DOIR_ERR_INVALID_ARG;
	if (arg_count != 0 && raw_args is null) return DoirStatus.DOIR_ERR_INVALID_ARG;
	return context.ops.callRaw(context, fp.string.slice(name), raw_args, arg_count, out_raw_result);
}

/// Returns a trap-safe, directly C-callable function pointer for `name` (compiling lazily if needed), or null if absent/unsupported (e.g. WASI).
///
/// Params:
///   context = Active context.
///   name = NUL-terminated function name.
///
/// Returns: Directly callable C function pointer, or null.
///
/// Examples:
/// ---
/// assert(doir_address_of(null, "f") is null);
/// ---
export extern(C) void* doir_address_of(DoirContext* context, const(char)* name) @trusted {
	if (context is null || context.ops is null || context.ops.addressOf is null || name is null || name[0] == '\0')
		return null;
	return context.ops.addressOf(context, fp.string.slice(name));
}

/// Sets or disables the cooperative per-call execution timeout on `context`.
///
/// Params:
///   context = Active context.
///   timeout_ns = Timeout in nanoseconds (`0` disables).
///
/// Returns: `DoirStatus` result code.
///
/// Examples:
/// ---
/// assert(doir_set_timeout_ns(null, 0) == DoirStatus.DOIR_ERR_INVALID_ARG);
/// ---
export extern(C) int doir_set_timeout_ns(DoirContext* context, ulong timeout_ns) @trusted {
	if (context is null || context.ops is null || context.ops.setTimeoutNs is null)
		return DoirStatus.DOIR_ERR_INVALID_ARG;
	return context.ops.setTimeoutNs(context, timeout_ns);
}

/// Updates the `std.os` sandbox bitmask on `context`.
///
/// Params:
///   context = Active context.
///   os_policy = Bitmask of `DoirOsPolicy` flags.
///
/// Returns: `DoirStatus` result code.
///
/// Examples:
/// ---
/// assert(doir_set_os_policy(null, 0) == DoirStatus.DOIR_ERR_INVALID_ARG);
/// ---
export extern(C) int doir_set_os_policy(DoirContext* context, uint os_policy) @trusted {
	if (context is null || context.ops is null || context.ops.setOsPolicy is null)
		return DoirStatus.DOIR_ERR_INVALID_ARG;
	return context.ops.setOsPolicy(context, os_policy);
}

/// Returns the most recent execution trap recorded by `context` (from `doir_call`, `doir_call_raw`, `doir_run_program`, or direct `doir_address_of` calls).
///
/// Params:
///   context = Active context.
///
/// Returns: Populated `DoirTrap`.
///
/// Examples:
/// ---
/// assert(doir_last_trap(null).code == DoirTrapCode.DOIR_TRAP_NONE);
/// ---
export extern(C) DoirTrap doir_last_trap(const(DoirContext)* context) @trusted {
	if (context is null || context.ops is null || context.ops.lastTrap is null) return DoirTrap.init;
	return context.ops.lastTrap(context);
}

/// Clears any recorded trap on `context`.
///
/// Params:
///   context = Active context.
///
/// Examples:
/// ---
/// doir_clear_trap(null);
/// ---
export extern(C) void doir_clear_trap(DoirContext* context) @trusted {
	if (context !is null && context.ops !is null && context.ops.clearTrap !is null)
		context.ops.clearTrap(context);
}

/// Returns the count of diagnostics currently cached on `context`.
///
/// Params:
///   context = Active context.
///
/// Returns: Diagnostic count.
///
/// Examples:
/// ---
/// assert(doir_diagnostic_count(null) == 0);
/// ---
export extern(C) size_t doir_diagnostic_count(const(DoirContext)* context) @trusted {
	if (context is null || context.ops is null || context.ops.diagnosticCount is null) return 0;
	return context.ops.diagnosticCount(context);
}

/// Reads diagnostic `index` from `context` into `*out_diag`.
///
/// Params:
///   context = Active context.
///   index = Zero-based diagnostic index.
///   out_diag = Receives diagnostic metadata and borrowed C strings.
///
/// Returns: `DoirStatus` result code.
///
/// Examples:
/// ---
/// DoirDiagnostic diag;
/// assert(doir_diagnostic_at(null, 0, &diag) == DoirStatus.DOIR_ERR_INVALID_ARG);
/// ---
export extern(C) int doir_diagnostic_at(const(DoirContext)* context, size_t index, DoirDiagnostic* out_diag) @trusted {
	if (context is null || context.ops is null || context.ops.diagnosticAt is null || out_diag is null)
		return DoirStatus.DOIR_ERR_INVALID_ARG;
	return context.ops.diagnosticAt(context, index, out_diag);
}

/// Renders all diagnostics on `context` as an Ariadne report (`libdiagnose`); caller frees with `doir_free_string`.
///
/// Params:
///   context = Active context.
///   color = True for ANSI color codes, false for plain text.
///
/// Returns: Newly allocated NUL-terminated string, or null on invalid handle or allocation refusal.
///
/// Examples:
/// ---
/// assert(doir_diagnostics_text(null, false) is null);
/// ---
export extern(C) char* doir_diagnostics_text(const(DoirContext)* context, bool color) @trusted {
	if (context is null || context.ops is null || context.ops.diagnosticsText is null) return null;
	immutable mode = color ? diagnose.render.ColorMode.ansi : diagnose.render.ColorMode.plain;
	return context.ops.diagnosticsText(context, mode);
}

/// Releases a string returned by `doir_diagnostics_text`.
///
/// Params:
///   text = Pointer to free (safe when null).
///
/// Examples:
/// ---
/// doir_free_string(null);
/// ---
export extern(C) void doir_free_string(char* text) @trusted {
	if (text !is null) cast(void) fp.pointer.allocator(text, 0);
}

/// Serializes the evaluated `std` level of `context` into `.bin.doir` bytes for warm zero-parse startup (free with `doir_free_bytes`).
///
/// Params:
///   context = Active context.
///   out_bytes = Receives allocated byte buffer.
///   out_len = Receives byte count.
///
/// Returns: `DoirStatus` result code.
///
/// Examples:
/// ---
/// assert(doir_export_std_bin(null, null, null) == DoirStatus.DOIR_ERR_INVALID_ARG);
/// ---
export extern(C) int doir_export_std_bin(DoirContext* context, ubyte** out_bytes, size_t* out_len) @trusted {
	if (context is null || context.ops is null || context.ops.exportStdBin is null || out_bytes is null || out_len is null)
		return DoirStatus.DOIR_ERR_INVALID_ARG;
	return context.ops.exportStdBin(context, out_bytes, out_len);
}

/// Exports the compiled `x64_comptime_jit` `.bin.doir` backend snapshot for warm Core JIT startup (free with `doir_free_bytes`).
///
/// Params:
///   context = Active context.
///   out_bytes = Receives allocated byte buffer.
///   out_len = Receives byte count.
///
/// Returns: `DoirStatus` result code.
///
/// Examples:
/// ---
/// assert(doir_export_backend_bin(null, null, null) == DoirStatus.DOIR_ERR_INVALID_ARG);
/// ---
export extern(C) int doir_export_backend_bin(DoirContext* context, ubyte** out_bytes, size_t* out_len) @trusted {
	if (context is null || context.ops is null || context.ops.exportBackendBin is null || out_bytes is null || out_len is null)
		return DoirStatus.DOIR_ERR_INVALID_ARG;
	return context.ops.exportBackendBin(context, out_bytes, out_len);
}

/// Releases a byte buffer returned by `doir_export_std_bin` or `doir_export_backend_bin`.
///
/// Params:
///   bytes = Pointer to free (safe when null).
///
/// Examples:
/// ---
/// doir_free_bytes(null);
/// ---
export extern(C) void doir_free_bytes(ubyte* bytes) @trusted {
	if (bytes !is null) cast(void) fp.pointer.allocator(bytes, 0);
}


// --- concrete CoreContext implementation (Mizu JIT & Core JIT) ---------------

private struct CoreContext {
	DoirContext header;
	int tier = DoirJitTier.DOIR_JIT_MIZU;
	ecrs.context.Context store;
	doir.core.strings.Strings strings;
	doir.core.positions.Positions positions;
	doir.core.evaluation.Evaluation evaluation;
	doir.core.comptime.ComptimeRunner comptimeRunner;
	doir.core.jit.Jit jit;
	doir.core.jit_native.NativeJitContext nativeContext;
	doir.core.std.os.OsTable osTable;
	uint osPolicy = DoirOsPolicy.DOIR_OS_SANDBOXED;
	ulong timeoutNs = 0;
	ecrs.registry.EntityId stdRoot = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId backendTargetRoot = ecrs.registry.invalidEntity;
	bool hasProgramLevel = false;
	fp.string.String preludeDir;
	fp.string.String backendDir;
	fp.string.String stdOsOverride;
	fp.dynarray.DynamicArray!ubyte cachedStdBytes;
	fp.dynarray.DynamicArray!ubyte cachedBackendBytes;
	DoirReadFileFn readFileFn = null;
	void* readFileUserdata = null;
	fp.dynarray.DynamicArray!(HostFnBinding*) hostBindings;
	fp.dynarray.DynamicArray!CachedDiagnostic diagnostics;
	fp.string.String lastTrapOwned;
}

private static immutable ContextOps coreContextOps = ContextOps(
	&coreDestroy,
	&coreTier,
	&coreBackendName,
	&coreRegisterHostFn,
	&coreRegisterNativeFn,
	&coreLoadSource,
	&coreLoadFile,
	&coreCompileAll,
	&coreCompileFunction,
	&coreHasFunction,
	&coreRunProgram,
	&coreCall,
	&coreCallRaw,
	&coreAddressOf,
	&coreSetTimeoutNs,
	&coreSetOsPolicy,
	&coreLastTrap,
	&coreClearTrap,
	&coreDiagnosticCount,
	&coreDiagnosticAt,
	&coreDiagnosticsText,
	&coreExportStdBin,
	&coreExportBackendBin,
	&coreBuilderEvaluation,
	&coreBuilderRoot,
	&coreBuilderFinish,
);

private int createCoreContext(int requestedTier, const(DoirOptions)* opts, DoirContext** outContext) @trusted {
	if (outContext is null) return DoirStatus.DOIR_ERR_INVALID_ARG;
	*outContext = null;
	if (opts is null) return DoirStatus.DOIR_ERR_INVALID_ARG;
	if (opts.struct_size != 0 && opts.struct_size != DoirOptions.sizeof) return DoirStatus.DOIR_ERR_INVALID_ARG;

	int activeTier = requestedTier;
	if (activeTier == DoirJitTier.DOIR_JIT_CORE && !doir.core.jit_native.supported) {
		if (!opts.allow_mizu_fallback) return DoirStatus.DOIR_ERR_UNSUPPORTED;
		activeTier = DoirJitTier.DOIR_JIT_MIZU;
	}

	auto context = cast(CoreContext*) fp.pointer.allocator(null, CoreContext.sizeof);
	if (context is null) return DoirStatus.DOIR_ERR_OOM;
	*context = CoreContext.init;
	context.header.ops = &coreContextOps;
	context.tier = activeTier;
	context.store = ecrs.context.create();
	context.evaluation = doir.core.evaluation.Evaluation(&context.store, &context.strings, &context.positions);
	context.evaluation.disableLoweringProvenance = opts.disable_lowering_provenance;
	context.osPolicy = opts.os_policy_set ? opts.os_policy : DoirOsPolicy.DOIR_OS_SANDBOXED;
	context.osTable = doir.core.std.os.sandboxedOsTable(context.osPolicy);
	context.timeoutNs = opts.timeout_ns;
	context.readFileFn = opts.read_file;
	context.readFileUserdata = cast(void*) opts.read_file_userdata;
	if (context.timeoutNs != 0) context.comptimeRunner.timeout = cast(double) context.timeoutNs / 1e9;
	doir.core.comptime.installComptimeHook(context.evaluation, context.comptimeRunner);

	immutable initStatus = initCorePreludeAndBackend(*context, *opts);
	if (initStatus != DoirStatus.DOIR_OK) {
		coreDestroy(&context.header);
		return initStatus;
	}
	*outContext = &context.header;
	return DoirStatus.DOIR_OK;
}

private int initCorePreludeAndBackend(ref CoreContext context, ref const DoirOptions opts) @trusted {
	if (!copyOptionStrings(context, opts)) return DoirStatus.DOIR_ERR_OOM;
	if (context.readFileFn !is null || fp.string.size(context.stdOsOverride) != 0) {
		context.evaluation.readFileHook = &coreReadFileHook;
		context.evaluation.readFileContext = &context;
	}
	immutable preludeStatus = loadCorePrelude(context, opts);
	if (preludeStatus != DoirStatus.DOIR_OK) return preludeStatus;
	context.jit = doir.core.jit.create(context.evaluation);
	if (context.tier == DoirJitTier.DOIR_JIT_CORE) {
		immutable backendStatus = initCoreNativeBackend(context, opts);
		if (backendStatus != DoirStatus.DOIR_OK) {
			if (!opts.allow_mizu_fallback) return backendStatus;
			context.tier = DoirJitTier.DOIR_JIT_MIZU;
		}
	}
	pushJitRuntimeConfig(context);
	return DoirStatus.DOIR_OK;
}

private bool copyOptionStrings(ref CoreContext context, ref const DoirOptions opts) @trusted {
	if (opts.prelude_dir !is null && opts.prelude_dir[0] != '\0') {
		const cloned = fp.string.clone(fp.string.slice(opts.prelude_dir));
		if (cloned.isNull) return false;
		context.preludeDir = cast(fp.string.String) cloned.get;
	}
	if (opts.backend_dir !is null && opts.backend_dir[0] != '\0') {
		const cloned = fp.string.clone(fp.string.slice(opts.backend_dir));
		if (cloned.isNull) return false;
		context.backendDir = cast(fp.string.String) cloned.get;
	}
	if (opts.std_os_source !is null && opts.std_os_source_len != 0) {
		const cloned = fp.string.clone(opts.std_os_source[0 .. opts.std_os_source_len]);
		if (cloned.isNull) return false;
		context.stdOsOverride = cast(fp.string.String) cloned.get;
	}
	return true;
}

private std.typecons.Nullable!(fp.string.String) coreReadFileHook(void* rawContext, const(char)[] path) @trusted {
	auto context = cast(CoreContext*) rawContext;
	if (context is null) return typeof(return).init;
	if (fp.string.size(context.stdOsOverride) != 0 && fp.string.endsWith(path, "standard.os.doir"))
		return fp.string.clone(fp.string.slice(context.stdOsOverride));
	if (context.readFileFn !is null) {
		const(char)* data = null;
		size_t length = 0;
		DoirReleaseFileFn release = null;
		if (context.readFileFn(context.readFileUserdata, path.ptr, path.length, &data, &length, &release)) {
			auto cloned = length == 0 ? fp.string.clone("") : (data !is null ? fp.string.clone(data[0 .. length]) : typeof(fp.string.clone("")).init);
			if (release !is null) release(context.readFileUserdata, data, length);
			return cloned;
		}
		if (fp.string.size(context.preludeDir) == 0 && fp.string.size(context.backendDir) == 0)
			return typeof(return).init;
	}
	return fp.io.readFile(path);
}

private fp.string.String joinDirPath(const(char)[] directory, const(char)[] relative) {
	if (directory.length == 0) return fp.string.clone(relative).get(fp.string.String.init);
	immutable needSlash = directory[$ - 1] != '/' && directory[$ - 1] != '\\';
	return needSlash
		? fp.string.joined(directory, "/", relative).get(fp.string.String.init)
		: fp.string.joined(directory, relative).get(fp.string.String.init);
}

private std.typecons.Nullable!(fp.string.String) readPreludeSource(ref const CoreContext context, const(char)* overridePtr, size_t overrideLen, const(char)[] relativePath, ref fp.string.String outPath) @trusted {
	outPath = joinDirPath(fp.string.slice(context.preludeDir), relativePath);
	if (outPath.isNull) return typeof(return).init;
	if (overridePtr !is null) {
		const slice = overrideLen != 0 ? overridePtr[0 .. overrideLen] : fp.string.slice(overridePtr);
		return fp.string.clone(slice);
	}
	return doir.core.evaluation.readSourceFile(context.evaluation, fp.string.slice(outPath));
}

private ecrs.registry.EntityId parseAndAttachFile(ref CoreContext context, const(char)[] path, fp.string.String text) {
	auto parsed = doir.core.parse.parse(context.store, context.strings, context.positions, fp.string.slice(text));
	if (parsed.isNull) {
		fp.string.free(text);
		return ecrs.registry.invalidEntity;
	}
	if (!doir.core.evaluation.addFile(context.evaluation, parsed.get.root, path, text)) {
		fp.string.free(text);
		return ecrs.registry.invalidEntity;
	}
	return parsed.get.root;
}

private int loadCorePrelude(ref CoreContext context, ref const DoirOptions opts) @trusted {
	fp.string.String compilerPath;
	scope(exit) fp.string.free(compilerPath);
	auto compilerText = readPreludeSource(context, opts.compiler_source, opts.compiler_source_len, "reference/compiler.doir", compilerPath);
	if (compilerText.isNull) return DoirStatus.DOIR_ERR_IO;
	auto machineText = fp.string.clone(doir.core.machine.source);
	if (machineText.isNull) {
		fp.string.free(compilerText.get);
		return DoirStatus.DOIR_ERR_OOM;
	}
	immutable machineRoot = parseAndAttachFile(context, "machine (T-Intrinsic)", machineText.get);
	immutable compilerRoot = parseAndAttachFile(context, fp.string.slice(compilerPath), compilerText.get);
	if (machineRoot == ecrs.registry.invalidEntity || compilerRoot == ecrs.registry.invalidEntity)
		return DoirStatus.DOIR_ERR_OOM;
	if (!doir.core.evaluation.addLevel(context.evaluation, machineRoot) || !doir.core.evaluation.addLevel(context.evaluation, compilerRoot))
		return DoirStatus.DOIR_ERR_OOM;
	if (hasAnySyntaxError(context.evaluation)) return DoirStatus.DOIR_ERR_PARSE;
	if (!evaluateLevel(context.evaluation, compilerRoot) || !evaluateLevel(context.evaluation, machineRoot))
		return DoirStatus.DOIR_ERR_SEMANTIC;
	return loadCoreStdLevel(context, opts);
}

private int loadCoreStdLevel(ref CoreContext context, ref const DoirOptions opts) @trusted {
	if (opts.std_bin_bytes !is null && opts.std_bin_len != 0) {
		const payload = opts.std_bin_bytes[0 .. opts.std_bin_len];
		immutable placeholder = ecrs.context.addEntity(context.store);
		if (placeholder == ecrs.registry.invalidEntity || !prependLevel(context.evaluation, placeholder))
			return DoirStatus.DOIR_ERR_OOM;
		immutable loaded = doir.core.modules.loadModuleInterface(context.evaluation, ecrs.registry.invalidEntity, payload, "std/standard.bin.doir", 0, doir.core.modules.TargetCheck.ignore);
		cast(void) ecrs.context.removeEntity(context.store, placeholder);
		if (loaded == ecrs.registry.invalidEntity) return DoirStatus.DOIR_ERR_PARSE;
		context.evaluation.levels[0] = loaded;
		if (!fp.dynarray.concatenate(context.cachedStdBytes, payload)) return DoirStatus.DOIR_ERR_OOM;
		context.stdRoot = loaded;
		return DoirStatus.DOIR_OK;
	}
	fp.string.String stdPath;
	scope(exit) fp.string.free(stdPath);
	auto stdText = readPreludeSource(context, opts.std_source, opts.std_source_len, "std/standard.doir", stdPath);
	if (stdText.isNull) return DoirStatus.DOIR_ERR_IO;
	immutable stdRoot = parseAndAttachFile(context, fp.string.slice(stdPath), stdText.get);
	if (stdRoot == ecrs.registry.invalidEntity) return DoirStatus.DOIR_ERR_OOM;
	if (!prependLevel(context.evaluation, stdRoot)) return DoirStatus.DOIR_ERR_OOM;
	if (!doir.core.paste.pasteFiles(context.evaluation, stdRoot)) return DoirStatus.DOIR_ERR_IO;
	if (hasAnySyntaxError(context.evaluation)) return DoirStatus.DOIR_ERR_PARSE;
	if (!evaluateLevel(context.evaluation, stdRoot)) return DoirStatus.DOIR_ERR_SEMANTIC;
	cast(void) doir.core.modifiers.freeze(context.evaluation, stdRoot);
	context.stdRoot = stdRoot;
	return DoirStatus.DOIR_OK;
}

private int initCoreNativeBackend(ref CoreContext context, ref const DoirOptions opts) @trusted {
	if (opts.backend_bin_bytes !is null && opts.backend_bin_len != 0) {
		const payload = opts.backend_bin_bytes[0 .. opts.backend_bin_len];
		if (!doir.core.jit_native.loadComptimeTargetFromBytes(context.evaluation, payload, "reference/backends.comptime_x64.bin.doir", context.backendTargetRoot))
			return DoirStatus.DOIR_ERR_PARSE;
		if (!fp.dynarray.concatenate(context.cachedBackendBytes, payload)) return DoirStatus.DOIR_ERR_OOM;
	} else {
		const dir = fp.string.size(context.backendDir) != 0 ? fp.string.slice(context.backendDir) : fp.string.slice(context.preludeDir);
		if (!doir.core.jit_native.ensureDefaultComptimeTarget(context.evaluation, dir, null, context.backendTargetRoot))
			return DoirStatus.DOIR_ERR_IO;
	}
	context.nativeContext = doir.core.jit_native.NativeJitContext(&context.evaluation, context.backendTargetRoot);
	return doir.core.jit.setNativeEngine(context.jit, doir.core.jit_native.nativeEngine(), &context.nativeContext)
		? DoirStatus.DOIR_OK : DoirStatus.DOIR_ERR_COMPILE;
}

private bool prependLevel(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId root) {
	if (!doir.core.evaluation.addLevel(evaluation, root)) return false;
	auto levels = fp.dynarray.slice(evaluation.levels);
	immutable count = levels.length;
	for (size_t i = count; i > 1; --i)
		levels[i - 1] = levels[i - 2];
	levels[0] = root;
	return true;
}

private bool evaluateLevel(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId root) {
	return doir.core.evaluation.evaluateFile!((ref state, declaration) => doir.core.semantics.evaluate(state, declaration, null))(evaluation, root)
		&& !evaluation.refused;
}

private bool hasAnySyntaxError(ref const doir.core.evaluation.Evaluation evaluation) {
	if (evaluation.store is null) return false;
	foreach (ref file; fp.dynarray.slice(evaluation.files)) {
		const errors = ecrs.context.findComponent!(doir.core.components.source.SyntaxErrors)(*evaluation.store, file.root);
		if (errors !is null && fp.dynarray.size(errors.errors) != 0) return true;
	}
	return false;
}

private bool hasAnyDiagnosticError(ref const doir.core.evaluation.Evaluation evaluation) {
	foreach (ref item; fp.dynarray.slice(evaluation.diagnostics))
		if (item.kind == diagnose.Kind.error) return true;
	return false;
}

private void pushJitRuntimeConfig(ref CoreContext context) {
	doir.core.jit.JitComptimeConfig config;
	config.timeoutNs = context.timeoutNs;
	config.enableDeadlinePoll = context.timeoutNs != 0;
	config.osTable = &context.osTable;
	config.comptimeMode = false;
	doir.core.jit.setComptimeConfig(context.jit, config);
}

private void coreDestroy(DoirContext* raw) @trusted {
	auto context = cast(CoreContext*) raw;
	if (context is null) return;
	doir.core.jit.free(context.jit);
	doir.core.comptime.free(context.comptimeRunner);
	doir.core.evaluation.free(context.evaluation);
	doir.core.positions.free(context.positions);
	doir.core.strings.free(context.strings);
	ecrs.context.free(context.store);
	foreach (binding; fp.dynarray.slice(context.hostBindings)) {
		if (binding !is null) {
			fp.string.free(binding.name);
			cast(void) fp.pointer.allocator(binding, 0);
		}
	}
	fp.dynarray.free(context.hostBindings);
	freeCachedDiagnostics(context.diagnostics);
	fp.string.free(context.preludeDir);
	fp.string.free(context.backendDir);
	fp.string.free(context.stdOsOverride);
	fp.dynarray.free(context.cachedStdBytes);
	fp.dynarray.free(context.cachedBackendBytes);
	fp.string.free(context.lastTrapOwned);
	cast(void) fp.pointer.allocator(context, 0);
}

// wrapper: ContextOps vtable slot for CoreContext.tier
private int coreTier(const(DoirContext)* raw) @trusted {
	return (cast(const(CoreContext)*) raw).tier;
}

private const(char)* coreBackendName(const(DoirContext)* raw) @trusted {
	static immutable char[5] mizuName = "mizu\0";
	static immutable char[4] x64Name = "x64\0";
	return (cast(const(CoreContext)*) raw).tier == DoirJitTier.DOIR_JIT_CORE ? x64Name.ptr : mizuName.ptr;
}

private int coreRegisterHostFn(DoirContext* raw, const(char)[] name, DoirHostFn callback, void* userdata) @trusted {
	auto context = cast(CoreContext*) raw;
	foreach (binding; fp.dynarray.slice(context.hostBindings)) {
		if (binding !is null && fp.string.slice(binding.name) == name) {
			binding.callback = callback;
			binding.userdata = userdata;
			return doir.core.jit.registerHostFunction(context.jit, name, &hostExternalTrampoline, binding)
				? DoirStatus.DOIR_OK : DoirStatus.DOIR_ERR_OOM;
		}
	}
	auto binding = cast(HostFnBinding*) fp.pointer.allocator(null, HostFnBinding.sizeof);
	if (binding is null) return DoirStatus.DOIR_ERR_OOM;
	*binding = HostFnBinding.init;
	const clonedName = fp.string.clone(name);
	if (clonedName.isNull) {
		cast(void) fp.pointer.allocator(binding, 0);
		return DoirStatus.DOIR_ERR_OOM;
	}
	binding.name = cast(fp.string.String) clonedName.get;
	binding.callback = callback;
	binding.userdata = userdata;
	if (!fp.dynarray.pushBack(context.hostBindings, binding) || !doir.core.jit.registerHostFunction(context.jit, name, &hostExternalTrampoline, binding)) {
		fp.string.free(binding.name);
		cast(void) fp.pointer.allocator(binding, 0);
		return DoirStatus.DOIR_ERR_OOM;
	}
	return DoirStatus.DOIR_OK;
}

private int coreRegisterNativeFn(DoirContext* raw, const(char)[] name, void* nativeEntry) @trusted {
	auto context = cast(CoreContext*) raw;
	return doir.core.jit.registerNativeFunction(context.jit, name, nativeEntry) ? DoirStatus.DOIR_OK : DoirStatus.DOIR_ERR_OOM;
}

private void clearEvaluationDiagnostics(ref doir.core.evaluation.Evaluation evaluation) {
	foreach (ref item; fp.dynarray.slice(evaluation.diagnostics))
		doir.core.diagnostics.free(item);
	fp.dynarray.clear(evaluation.diagnostics);
	evaluation.pendingAt = ecrs.registry.invalidEntity;
	evaluation.pendingReason = null;
	evaluation.refused = false;
}

private int coreLoadSource(DoirContext* raw, const(char)[] virtualPath, const(char)[] source) @trusted {
	auto context = cast(CoreContext*) raw;
	clearEvaluationDiagnostics(context.evaluation);
	doir.core.jit.clearLastTrap(context.jit);
	auto owned = fp.string.clone(source);
	if (owned.isNull && source.length != 0) return DoirStatus.DOIR_ERR_OOM;
	immutable progRoot = parseAndAttachFile(*context, virtualPath, owned.isNull ? fp.string.String.init : owned.get);
	if (progRoot == ecrs.registry.invalidEntity) return DoirStatus.DOIR_ERR_OOM;

	if (context.hasProgramLevel) {
		context.evaluation.levels[0] = progRoot;
		doir.core.jit.invalidateAllSlots(context.jit);
	} else {
		if (!prependLevel(context.evaluation, progRoot)) return DoirStatus.DOIR_ERR_OOM;
		context.hasProgramLevel = true;
	}
	context.evaluation.program = progRoot;

	const syntaxErrs = ecrs.context.findComponent!(doir.core.components.source.SyntaxErrors)(context.store, progRoot);
	if (syntaxErrs !is null && fp.dynarray.size(syntaxErrs.errors) != 0) {
		collectEvaluationDiagnostics(context.evaluation, context.diagnostics);
		return DoirStatus.DOIR_ERR_PARSE;
	}
	if (!doir.core.paste.pasteFiles(context.evaluation, progRoot)) {
		collectEvaluationDiagnostics(context.evaluation, context.diagnostics);
		return DoirStatus.DOIR_ERR_IO;
	}
	if (hasAnySyntaxError(context.evaluation)) {
		collectEvaluationDiagnostics(context.evaluation, context.diagnostics);
		return DoirStatus.DOIR_ERR_PARSE;
	}
	immutable evaluated = evaluateLevel(context.evaluation, progRoot);
	if (!evaluated && !hasAnyDiagnosticError(context.evaluation)) return DoirStatus.DOIR_ERR_OOM;
	if (hasAnyDiagnosticError(context.evaluation)) {
		collectEvaluationDiagnostics(context.evaluation, context.diagnostics);
		return DoirStatus.DOIR_ERR_SEMANTIC;
	}
	if (context.evaluation.pendingAt != ecrs.registry.invalidEntity) {
		const reason = context.evaluation.pendingReason.length != 0 ? context.evaluation.pendingReason : "feature requires Full JIT (`libdoir`)";
		cast(void) doir.core.evaluation.report(context.evaluation, context.evaluation.pendingAt, diagnose.Kind.error, reason, "use `doir_full_jit_create` from `<doir.h>` for full-profile constructs");
		collectEvaluationDiagnostics(context.evaluation, context.diagnostics);
		return DoirStatus.DOIR_ERR_UNSUPPORTED;
	}
	collectEvaluationDiagnostics(context.evaluation, context.diagnostics);
	return DoirStatus.DOIR_OK;
}

private int coreLoadFile(DoirContext* raw, const(char)[] path) @trusted {
	auto context = cast(CoreContext*) raw;
	auto read = doir.core.evaluation.readSourceFile(context.evaluation, path);
	if (read.isNull) return DoirStatus.DOIR_ERR_IO;
	scope(exit) fp.string.free(read.get);
	return coreLoadSource(raw, path, fp.string.slice(read.get));
}

private int coreCompileAll(DoirContext* raw) @trusted {
	auto context = cast(CoreContext*) raw;
	if (!context.hasProgramLevel) return DoirStatus.DOIR_ERR_INVALID_ARG;
	immutable ok = doir.core.jit.compileAll(context.jit);
	collectEvaluationDiagnostics(context.evaluation, context.diagnostics);
	return ok ? DoirStatus.DOIR_OK : DoirStatus.DOIR_ERR_COMPILE;
}

private int coreCompileFunction(DoirContext* raw, const(char)[] name) @trusted {
	auto context = cast(CoreContext*) raw;
	immutable routine = doir.core.jit.findTopLevelFunction(context.jit, name);
	if (routine == ecrs.registry.invalidEntity) return DoirStatus.DOIR_ERR_NOT_FOUND;
	immutable ok = doir.core.jit.compileFunction(context.jit, routine, null);
	collectEvaluationDiagnostics(context.evaluation, context.diagnostics);
	return ok ? DoirStatus.DOIR_OK : DoirStatus.DOIR_ERR_COMPILE;
}

private bool coreHasFunction(const(DoirContext)* raw, const(char)[] name) @trusted {
	const context = cast(const(CoreContext)*) raw;
	return doir.core.jit.findTopLevelFunction(context.jit, name) != ecrs.registry.invalidEntity;
}

private int coreRunProgram(DoirContext* raw, DoirValue* outResult) @trusted {
	auto context = cast(CoreContext*) raw;
	if (!context.hasProgramLevel) return DoirStatus.DOIR_ERR_INVALID_ARG;
	ulong resultBits;
	resultBits = 0;
	if (!doir.core.jit.callProgram(context.jit, resultBits)) {
		collectEvaluationDiagnostics(context.evaluation, context.diagnostics);
		return doir.core.jit.lastTrapCode(context.jit) != doir.core.jit.TrapCode.none ? DoirStatus.DOIR_ERR_TRAP : DoirStatus.DOIR_ERR_COMPILE;
	}
	if (outResult !is null) {
		outResult.kind = DoirValueKind.DOIR_VAL_VOID;
		outResult.as.raw = 0;
	}
	return DoirStatus.DOIR_OK;
}

private int coreCall(DoirContext* raw, const(char)[] name, const(DoirValue)* arguments, size_t argCount, DoirValue* outResult) @trusted {
	auto context = cast(CoreContext*) raw;
	immutable routine = doir.core.jit.findTopLevelFunction(context.jit, name);
	if (routine == ecrs.registry.invalidEntity) return DoirStatus.DOIR_ERR_NOT_FOUND;
	doir.core.jit.FunctionSignature signature;
	if (!doir.core.jit.signatureOf(context.evaluation, routine, signature)) return DoirStatus.DOIR_ERR_UNSUPPORTED;
	if (argCount != signature.paramCount) return DoirStatus.DOIR_ERR_ARITY_MISMATCH;
	ulong[doir.core.lowering.maxArguments] rawArgs = 0;
	foreach (i; 0 .. argCount)
		if (!doirValueToBits(signature.paramKinds[i], arguments[i], rawArgs[i]))
			return DoirStatus.DOIR_ERR_TYPE_MISMATCH;
	ulong resultBits;
	resultBits = 0;
	if (!doir.core.jit.call(context.jit, routine, argCount == 0 ? null : rawArgs[0 .. argCount], resultBits)) {
		collectEvaluationDiagnostics(context.evaluation, context.diagnostics);
		return doir.core.jit.lastTrapCode(context.jit) != doir.core.jit.TrapCode.none ? DoirStatus.DOIR_ERR_TRAP : DoirStatus.DOIR_ERR_COMPILE;
	}
	if (outResult !is null) *outResult = bitsToDoirValue(signature.returnKind, resultBits);
	return DoirStatus.DOIR_OK;
}

private int coreCallRaw(DoirContext* raw, const(char)[] name, const(ulong)* rawArgs, size_t argCount, ulong* outRawResult) @trusted {
	auto context = cast(CoreContext*) raw;
	immutable routine = doir.core.jit.findTopLevelFunction(context.jit, name);
	if (routine == ecrs.registry.invalidEntity) return DoirStatus.DOIR_ERR_NOT_FOUND;
	if (argCount > doir.core.lowering.maxArguments) return DoirStatus.DOIR_ERR_ARITY_MISMATCH;
	doir.core.jit.FunctionSignature signature;
	if (doir.core.jit.signatureOf(context.evaluation, routine, signature) && argCount != signature.paramCount)
		return DoirStatus.DOIR_ERR_ARITY_MISMATCH;
	ulong resultBits;
	resultBits = 0;
	if (!doir.core.jit.call(context.jit, routine, argCount == 0 ? null : rawArgs[0 .. argCount], resultBits)) {
		collectEvaluationDiagnostics(context.evaluation, context.diagnostics);
		return doir.core.jit.lastTrapCode(context.jit) != doir.core.jit.TrapCode.none ? DoirStatus.DOIR_ERR_TRAP : DoirStatus.DOIR_ERR_COMPILE;
	}
	if (outRawResult !is null) *outRawResult = resultBits;
	return DoirStatus.DOIR_OK;
}

private void* coreAddressOf(DoirContext* raw, const(char)[] name) @trusted {
	auto context = cast(CoreContext*) raw;
	immutable routine = doir.core.jit.findTopLevelFunction(context.jit, name);
	if (routine == ecrs.registry.invalidEntity) return null;
	if (!doir.core.jit.compileFunction(context.jit, routine, null)) {
		collectEvaluationDiagnostics(context.evaluation, context.diagnostics);
		return null;
	}
	return doir.core.jit.addressOf(context.jit, routine);
}

private int coreSetTimeoutNs(DoirContext* raw, ulong timeoutNs) @trusted {
	auto context = cast(CoreContext*) raw;
	immutable wasPolling = context.jit.comptimeConfig.enableDeadlinePoll;
	context.timeoutNs = timeoutNs;
	context.comptimeRunner.timeout = timeoutNs == 0 ? 0.0 : cast(double) timeoutNs / 1e9;
	pushJitRuntimeConfig(*context);
	if (!wasPolling && timeoutNs != 0)
		doir.core.jit.invalidateAllSlots(context.jit);
	return DoirStatus.DOIR_OK;
}

private int coreSetOsPolicy(DoirContext* raw, uint osPolicy) @trusted {
	auto context = cast(CoreContext*) raw;
	context.osPolicy = osPolicy;
	context.osTable = doir.core.std.os.sandboxedOsTable(osPolicy);
	pushJitRuntimeConfig(*context);
	return DoirStatus.DOIR_OK;
}

private DoirTrap coreLastTrap(const(DoirContext)* raw) @trusted {
	auto context = cast(CoreContext*) raw;
	immutable trap = doir.core.jit.lastTrapCode(context.jit);
	if (trap == doir.core.jit.TrapCode.none) return DoirTrap.init;
	const failure = doir.core.jit.lastFailure(context.jit);
	fp.string.free(context.lastTrapOwned);
	if (failure.length != 0) {
		const cloned = fp.string.clone(failure);
		if (!cloned.isNull) context.lastTrapOwned = cast(fp.string.String) cloned.get;
	}
	const owned = fp.string.slice(context.lastTrapOwned);
	return DoirTrap(toCTrapCode(trap), owned.length != 0 ? owned.ptr : null, owned.length);
}

private void coreClearTrap(DoirContext* raw) @trusted {
	auto context = cast(CoreContext*) raw;
	doir.core.jit.clearLastTrap(context.jit);
	fp.string.free(context.lastTrapOwned);
}

// wrapper: ContextOps vtable slot for CoreContext diagnostic count
private size_t coreDiagnosticCount(const(DoirContext)* raw) @trusted {
	return fp.dynarray.size((cast(const(CoreContext)*) raw).diagnostics);
}

private int coreDiagnosticAt(const(DoirContext)* raw, size_t index, DoirDiagnostic* outDiag) @trusted {
	const context = cast(const(CoreContext)*) raw;
	if (index >= fp.dynarray.size(context.diagnostics)) return DoirStatus.DOIR_ERR_INVALID_ARG;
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
	return DoirStatus.DOIR_OK;
}

// wrapper: ContextOps vtable slot for CoreContext Ariadne report rendering
private char* coreDiagnosticsText(const(DoirContext)* raw, diagnose.render.ColorMode colorMode) @trusted {
	return renderEvaluationDiagnostics((cast(const(CoreContext)*) raw).evaluation, colorMode);
}

private int coreExportStdBin(DoirContext* raw, ubyte** outBytes, size_t* outLen) @trusted {
	auto context = cast(CoreContext*) raw;
	if (fp.dynarray.size(context.cachedStdBytes) != 0)
		return allocCBytes(fp.dynarray.slice(context.cachedStdBytes), outBytes, outLen);
	if (context.stdRoot == ecrs.registry.invalidEntity) return DoirStatus.DOIR_ERR_INVALID_ARG;
	doir.core.modules.WriteOptions writeOpts;
	writeOpts.sourcePath = "std/standard.doir";
	writeOpts.includeAll = true;
	writeOpts.eagerBodies = true;
	writeOpts.overrideSensitivity = true;
	writeOpts.targetSensitivity = doir.core.evaluation.TargetSensitivity.machineNamespace;
	writeOpts.targetFingerprint = 1;
	auto written = doir.core.modules.writeModule(context.evaluation, context.stdRoot, writeOpts);
	if (written.isNull) return DoirStatus.DOIR_ERR_COMPILE;
	scope(exit) doir.core.modules.free(written.get);
	return allocCBytes(fp.dynarray.slice(written.get.bytes), outBytes, outLen);
}

private int coreExportBackendBin(DoirContext* raw, ubyte** outBytes, size_t* outLen) @trusted {
	auto context = cast(CoreContext*) raw;
	if (fp.dynarray.size(context.cachedBackendBytes) != 0)
		return allocCBytes(fp.dynarray.slice(context.cachedBackendBytes), outBytes, outLen);
	const dir = fp.string.size(context.backendDir) != 0 ? fp.string.slice(context.backendDir) : fp.string.slice(context.preludeDir);
	fp.dynarray.DynamicArray!ubyte bytes;
	scope(exit) fp.dynarray.free(bytes);
	if (!doir.core.jit_native.exportDefaultBackendBytes(context.evaluation, dir, null, bytes))
		return DoirStatus.DOIR_ERR_IO;
	return allocCBytes(fp.dynarray.slice(bytes), outBytes, outLen);
}

// wrapper: ContextOps vtable slot returning CoreContext's evaluation for `doir_builder_*`
private doir.core.evaluation.Evaluation* coreBuilderEvaluation(DoirContext* raw) @trusted {
	return &(cast(CoreContext*) raw).evaluation;
}

private ecrs.registry.EntityId coreBuilderRoot(DoirContext* raw) @trusted {
	auto context = cast(CoreContext*) raw;
	if (context.hasProgramLevel && context.evaluation.program != ecrs.registry.invalidEntity)
		return context.evaluation.program;
	immutable root = doir.core.builders.createRoot(context.store).block;
	if (root == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	if (!doir.core.evaluation.addFile(context.evaluation, root, "<builder>", fp.string.String.init)
		|| !prependLevel(context.evaluation, root))
		return ecrs.registry.invalidEntity;
	context.hasProgramLevel = true;
	context.evaluation.program = root;
	return root;
}

private int coreBuilderFinish(DoirContext* raw) @trusted {
	auto context = cast(CoreContext*) raw;
	if (!context.hasProgramLevel || context.evaluation.program == ecrs.registry.invalidEntity)
		return DoirStatus.DOIR_ERR_INVALID_ARG;
	clearEvaluationDiagnostics(context.evaluation);
	doir.core.jit.clearLastTrap(context.jit);
	doir.core.jit.invalidateAllSlots(context.jit);
	immutable evaluated = evaluateLevel(context.evaluation, context.evaluation.program);
	if (!evaluated && !hasAnyDiagnosticError(context.evaluation)) return DoirStatus.DOIR_ERR_OOM;
	collectEvaluationDiagnostics(context.evaluation, context.diagnostics);
	return hasAnyDiagnosticError(context.evaluation) ? DoirStatus.DOIR_ERR_SEMANTIC : DoirStatus.DOIR_OK;
}


// --- diagnostic conversion helpers -------------------------------------------

private int severityOf(diagnose.Kind kind) {
	if (kind == diagnose.Kind.error) return DoirDiagSeverity.DOIR_DIAG_ERROR;
	if (kind == diagnose.Kind.warning) return DoirDiagSeverity.DOIR_DIAG_WARNING;
	return DoirDiagSeverity.DOIR_DIAG_INFO;
}

private void pushCachedDiagnostic(ref fp.dynarray.DynamicArray!CachedDiagnostic items, int severity, const(char)[] message, const(char)[] hint, const(char)[] filePath, size_t line, size_t column) {
	CachedDiagnostic entry;
	entry.severity = severity;
	entry.line = line;
	entry.column = column;
	if (message.length != 0) entry.message = fp.string.clone(message).get(fp.string.String.init);
	if (hint.length != 0) entry.hint = fp.string.clone(hint).get(fp.string.String.init);
	if (filePath.length != 0) entry.file = fp.string.clone(filePath).get(fp.string.String.init);
	if (!fp.dynarray.pushBack(items, entry)) {
		fp.string.free(entry.message);
		fp.string.free(entry.hint);
		fp.string.free(entry.file);
	}
}

private void collectFileSyntaxErrors(ref const ecrs.context.Context store, ref const doir.core.evaluation.File file, ref fp.dynarray.DynamicArray!CachedDiagnostic items) {
	const errors = ecrs.context.findComponent!(doir.core.components.source.SyntaxErrors)(store, file.root);
	if (errors is null) return;
	const text = fp.string.slice(file.text);
	const path = fp.string.slice(file.path);
	foreach (ref error; fp.dynarray.slice(errors.errors)) {
		immutable lc = diagnose.lineColumn(text, error.at);
		pushCachedDiagnostic(items, DoirDiagSeverity.DOIR_DIAG_ERROR, fp.string.slice(error.message), fp.string.slice(error.hint), path, lc.line, lc.column);
	}
}

private void appendEvaluationDiagnostic(ref const doir.core.evaluation.Evaluation evaluation, ref const doir.core.diagnostics.Diagnostic diagnostic, ref fp.dynarray.DynamicArray!CachedDiagnostic items) {
	const(char)[] filePath = null;
	size_t line = 0;
	size_t column = 0;
	const where = locateCoreEntity(evaluation, diagnostic.subject);
	if (!where.isNull) {
		filePath = where.get.lineColumn.file;
		line = where.get.lineColumn.start.line;
		column = where.get.lineColumn.start.column;
	}
	pushCachedDiagnostic(items, severityOf(diagnostic.kind), fp.string.slice(diagnostic.message), fp.string.slice(diagnostic.hint), filePath, line, column);
}

private std.typecons.Nullable!(diagnose.Location) locateCoreEntity(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity) {
	if (entity == ecrs.registry.invalidEntity || evaluation.store is null) return typeof(return).init;
	if (const annotated = ecrs.context.findComponent!(doir.core.components.source.SourceAnnotation)(*evaluation.store, entity))
		return typeof(return)(diagnose.Location(annotated.location));
	const found = doir.core.locations.rootRange(*evaluation.store, entity);
	if (found.isNull) return typeof(return).init;
	const file = doir.core.evaluation.fileOf(evaluation, found.get.root);
	if (file is null) return typeof(return).init;
	return doir.core.locations.locationOf(*evaluation.store, entity, fp.string.slice(file.path), fp.string.slice(file.text));
}

private bool pushFileSyntaxErrors(ref const ecrs.context.Context store, ref const doir.core.evaluation.File file, ref diagnose.Manager manager) {
	const errors = ecrs.context.findComponent!(doir.core.components.source.SyntaxErrors)(store, file.root);
	if (errors is null) return true;
	const text = fp.string.slice(file.text);
	const path = fp.string.slice(file.path);
	foreach (ref error; fp.dynarray.slice(errors.errors)) {
		diagnose.Diagnostic output;
		output.kind = diagnose.Kind.error;
		immutable at = diagnose.lineColumn(text, error.at);
		output.location = diagnose.Location(diagnose.LineColumnRange(path, at, at));
		auto message = fp.string.clone(fp.string.slice(error.message));
		const hintText = fp.string.slice(error.hint);
		auto note = hintText.length != 0 ? fp.string.clone(hintText) : fp.string.clone("check the syntax near this token");
		if (!message.isNull) output.message = message.get;
		if (!note.isNull) output.note = note.get;
		if (!message.isNull && !note.isNull && diagnose.push(manager, output) !is null) continue;
		diagnose.free(output);
		return false;
	}
	return true;
}

private bool pushEvaluationDiagnostic(ref const doir.core.evaluation.Evaluation evaluation, ref const doir.core.diagnostics.Diagnostic diagnostic, ref diagnose.Manager manager) {
	diagnose.Diagnostic output;
	output.kind = diagnostic.kind;
	output.code = doir.core.diagnostics.ruleCode(fp.string.slice(diagnostic.message));
	const location = locateCoreEntity(evaluation, diagnostic.subject);
	if (!location.isNull) output.location = location.get;
	auto message = fp.string.clone(fp.string.slice(diagnostic.message));
	bool ok = !message.isNull;
	if (ok) output.message = message.get;
	if (ok && !diagnostic.hint.isNull) ok = attachCoreAnnotation(output, location, fp.string.slice(diagnostic.hint), true);
	foreach (ref annotation; fp.dynarray.slice(diagnostic.annotations)) {
		if (!ok) break;
		const where = locateCoreEntity(evaluation, annotation.target);
		if (!where.isNull) ok = attachCoreAnnotation(output, where, fp.string.slice(annotation.message), false);
	}
	if (ok && diagnose.push(manager, output) !is null) return true;
	diagnose.free(output);
	return false;
}

private bool attachCoreAnnotation(ref diagnose.Diagnostic diagnostic, std.typecons.Nullable!(diagnose.Location) where, const(char)[] text, bool primary) {
	auto copied = fp.string.clone(text);
	if (copied.isNull) return text.length == 0;
	if (where.isNull) {
		if (primary) {
			diagnostic.note = copied.get;
			return true;
		}
		fp.string.free(copied.get);
		return true;
	}
	auto annotation = diagnose.Diagnostic.Annotation(where.get, diagnose.Ansi.magenta, copied.get);
	if (primary ? diagnose.pushAnnotationAtStart(diagnostic, annotation) : fp.dynarray.pushBack(diagnostic.annotations, annotation))
		return true;
	fp.string.free(copied.get);
	return false;
}


// --- tests -------------------------------------------------------------------

version(unittest) {
	private extern(C) ulong capiNativeAdd(ulong left, ulong right) {
		return left + right + 10;
	}

	private extern(C) int capiHostCallback(void* userdata, const(DoirValue)* arguments, size_t argCount, DoirValue* outResult, const(char)** outError, size_t* outErrorLen) @trusted {
		if (argCount != 1) return DoirStatus.DOIR_ERR_ARITY_MISMATCH;
		if (arguments[0].as.u64 == 999) {
			static immutable char[10] boom = "host boom\0";
			*outError = boom.ptr;
			*outErrorLen = 9;
			return DoirStatus.DOIR_ERR_TRAP;
		}
		auto scale = cast(ulong*) userdata;
		outResult.kind = DoirValueKind.DOIR_VAL_U64;
		outResult.as.u64 = arguments[0].as.u64 * (*scale);
		return DoirStatus.DOIR_OK;
	}

	private const(char)* findTestPreludeDir() {
		auto direct = fp.io.readFile("reference/compiler.doir");
		if (!direct.isNull) {
			fp.string.free(direct.get);
			return ".";
		}
		auto parent = fp.io.readFile("../reference/compiler.doir");
		if (!parent.isNull) {
			fp.string.free(parent.get);
			return "..";
		}
		return null;
	}

	private void exerciseCoreContext(DoirContext* context, int expectedTier) @trusted {
		assert(doir_context_tier(context) == expectedTier, "tier matches requested JIT");
		ulong scale = 3;
		assert(doir_register_native_fn(context, "c_add", cast(void*) &capiNativeAdd) == DoirStatus.DOIR_OK, "registers native fn");
		assert(doir_register_host_fn(context, "c_scale", &capiHostCallback, &scale) == DoirStatus.DOIR_OK, "registers host fn");

		static immutable string script =
			"c_add : (a: std.numbers.u64, b: std.numbers.u64) -> std.numbers.u64\n"
			~ "c_scale : (x: std.numbers.u64) -> std.numbers.u64\n"
			~ "compute : (a: std.numbers.u64, b: std.numbers.u64) -> std.numbers.u64 = {\n"
			~ "\tsum : std.numbers.u64 = c_add(a, b)\n"
			~ "\tscaled : std.numbers.u64 = c_scale(sum)\n"
			~ "\t_ : _ = std.return(scaled)\n}\n"
			~ "div_fn : (a: std.numbers.u64, b: std.numbers.u64) -> std.numbers.u64 = {\n"
			~ "\tq : std.numbers.u64 = std.integer.divide(a, b)\n\t_ : _ = std.return(q)\n}\n"
			~ "try_stdout : () -> std.os.result = {\n"
			~ "\th : std.os.result = std.os.files.standard_output()\n"
			~ "\t_ : _ = std.return(h)\n}\n";
		assert(doir_load_source(context, "script.doir", script.ptr, script.length) == DoirStatus.DOIR_OK, "loads script");
		assert(doir_has_function(context, "compute"), "finds compute");
		assert(!doir_has_function(context, "missing"), "missing fn absent");

		DoirValue[2] callArguments;
		callArguments[0].kind = DoirValueKind.DOIR_VAL_U64;
		callArguments[0].as.u64 = 5;
		callArguments[1].kind = DoirValueKind.DOIR_VAL_U64;
		callArguments[1].as.u64 = 7;
		DoirValue result;
		assert(doir_call(context, "compute", callArguments.ptr, 2, &result) == DoirStatus.DOIR_OK, "doir_call compute succeeds");
		assert(result.kind == DoirValueKind.DOIR_VAL_U64, "result kind is u64");
		assert(result.as.u64 == 66, "compute(5, 7) == (5 + 7 + 10) * 3 == 66");
		assert(doir_call(context, "compute", callArguments.ptr, 1, &result) == DoirStatus.DOIR_ERR_ARITY_MISMATCH, "arity mismatch detected");
		callArguments[0].kind = DoirValueKind.DOIR_VAL_F64;
		assert(doir_call(context, "compute", callArguments.ptr, 2, &result) == DoirStatus.DOIR_ERR_TYPE_MISMATCH, "type mismatch detected");

		immutable ulong[2] rawArgs = [4, 6];
		ulong rawResult = 0;
		assert(doir_call_raw(context, "compute", rawArgs.ptr, 2, &rawResult) == DoirStatus.DOIR_OK, "doir_call_raw succeeds");
		assert(rawResult == 60, "raw compute(4, 6) == 60");

		DoirValue fdRes;
		assert(doir_call(context, "try_stdout", null, 0, &fdRes) == DoirStatus.DOIR_OK, "sandboxed try_stdout runs");
		immutable long deniedFd = fdRes.kind == DoirValueKind.DOIR_VAL_I32 ? fdRes.as.i32 : fdRes.as.i64;
		assert(deniedFd < 0, "sandboxed stdout returns unsupported error");
		assert(doir_set_os_policy(context, DoirOsPolicy.DOIR_OS_LIVE) == DoirStatus.DOIR_OK, "upgrades os policy to live");
		assert(doir_call(context, "try_stdout", null, 0, &fdRes) == DoirStatus.DOIR_OK, "live try_stdout runs");
		immutable long liveFd = fdRes.kind == DoirValueKind.DOIR_VAL_I32 ? fdRes.as.i32 : fdRes.as.i64;
		assert(liveFd >= 0, "live stdout succeeds");

		const rawCompute = doir_address_of(context, "compute");
		const rawDiv = doir_address_of(context, "div_fn");
		version(WASI) {
			assert(rawCompute is null, "WASI addressOf returns null");
		} else {
			assert(rawCompute !is null, "native addressOf returns callable pointer");
			alias ComputeFn = extern(C) ulong function(ulong, ulong) @nogc nothrow;
			auto computeFn = cast(ComputeFn) rawCompute;
			assert(computeFn(1, 2) == 39, "direct addressOf call returns (1 + 2 + 10) * 3 == 39");
			assert(computeFn(100, 200) == 930, "direct addressOf call preserves full 64-bit width (> 255)");
			auto divFn = cast(ComputeFn) rawDiv;
			assert(divFn(10, 0) == 0, "trapped direct addressOf call returns 0 safely");
			const trapped = doir_last_trap(context);
			assert(trapped.code == DoirTrapCode.DOIR_TRAP_UNDEFINED_OP, "div-by-zero trap recorded");
			doir_clear_trap(context);
			assert(doir_last_trap(context).code == DoirTrapCode.DOIR_TRAP_NONE, "clearTrap resets trap");
		}
	}
}

@system unittest { // Mizu JIT, Core JIT, warm `.bin.doir` export/reload, and Ariadne diagnostics via C API
	const preludeDir = findTestPreludeDir();
	if (preludeDir is null) return;

	DoirOptions opts;
	doir_options_init(&opts);
	opts.prelude_dir = preludeDir;

	DoirContext* mizuContext = null;
	assert(doir_mizu_jit_create(&opts, &mizuContext) == DoirStatus.DOIR_OK, "creates Mizu JIT context");
	scope(exit) doir_context_destroy(mizuContext);

	// Export std .bin.doir BEFORE running any user program so unresolved std aliases are exercised on reload.
	ubyte* stdBytes = null;
	size_t stdLen = 0;
	assert(doir_export_std_bin(mizuContext, &stdBytes, &stdLen) == DoirStatus.DOIR_OK, "exports std .bin.doir");
	assert(stdBytes !is null, "std .bin.doir pointer is non-null");
	assert(stdLen > 16, "std .bin.doir is non-empty");
	scope(exit) doir_free_bytes(stdBytes);

	exerciseCoreContext(mizuContext, DoirJitTier.DOIR_JIT_MIZU);

	DoirOptions warmOpts;
	doir_options_init(&warmOpts);
	warmOpts.prelude_dir = preludeDir;
	warmOpts.std_bin_bytes = stdBytes;
	warmOpts.std_bin_len = stdLen;
	DoirContext* warmMizu = null;
	assert(doir_mizu_jit_create(&warmOpts, &warmMizu) == DoirStatus.DOIR_OK, "creates warm Mizu context from std_bin_bytes");
	scope(exit) doir_context_destroy(warmMizu);
	static immutable string badSource = "x : std.u8 = unknown_name\n";
	assert(doir_load_source(warmMizu, "bad.doir", badSource.ptr, badSource.length) == DoirStatus.DOIR_ERR_SEMANTIC, "reports semantic error");
	assert(doir_diagnostic_count(warmMizu) >= 1, "caches structured diagnostics");
	DoirDiagnostic firstDiag;
	assert(doir_diagnostic_at(warmMizu, 0, &firstDiag) == DoirStatus.DOIR_OK, "reads first diagnostic");
	assert(firstDiag.line == 1, "diagnostic reports line 1");
	char* report = doir_diagnostics_text(warmMizu, false);
	assert(report !is null, "renders Ariadne diagnostics text");
	assert(fp.string.contains(fp.string.slice(report), "bad.doir", 0), "Ariadne report includes filename");
	doir_free_string(report);

	static if (doir.core.jit_native.supported) {
		DoirContext* coreContext = null;
		assert(doir_core_jit_create(&opts, &coreContext) == DoirStatus.DOIR_OK, "creates Core JIT context");
		scope(exit) doir_context_destroy(coreContext);
		exerciseCoreContext(coreContext, DoirJitTier.DOIR_JIT_CORE);

		ubyte* backendBytes = null;
		size_t backendLen = 0;
		assert(doir_export_backend_bin(coreContext, &backendBytes, &backendLen) == DoirStatus.DOIR_OK, "exports backend .bin.doir");
		assert(backendBytes !is null, "backend .bin.doir pointer is non-null");
		assert(backendLen > 16, "backend .bin.doir is non-empty");
		scope(exit) doir_free_bytes(backendBytes);

		warmOpts.backend_bin_bytes = backendBytes;
		warmOpts.backend_bin_len = backendLen;
		warmOpts.disable_lowering_provenance = true;
		DoirContext* warmCore = null;
		assert(doir_core_jit_create(&warmOpts, &warmCore) == DoirStatus.DOIR_OK, "creates warm Core JIT context from std + backend .bin.doir");
		scope(exit) doir_context_destroy(warmCore);
		exerciseCoreContext(warmCore, DoirJitTier.DOIR_JIT_CORE);
	}
}
