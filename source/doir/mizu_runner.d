/// Portable in-process Mizu binary runner (`O-Format`, `mizu.portable_format`).
/// Decodes and executes compiled `.mizu` bytecode images directly on the embedded Mizu VM regardless of host platform (x86-64, ARM64, Windows, macOS, Linux, or wasm32-wasi).
///
/// Examples:
/// ---
/// static immutable ubyte[16] header = [0, 0, 0, 0, 0, 0, 0, 0, 'M', 'I', 'Z', 'U', 0, 0, 0, 0];
/// assert(isPortableMizuBytes(header[]));
/// assert(!isPortableMizuBytes(header[0 .. 8]));
/// ---
module doir.mizu_runner;

static import fp.dynarray;
static import fp.io;
static import fp.string;
static import mizu.opcode;
static import mizu.portable_format;
static import mizu.serialize;

version(unittest) static import mizu.instructions.core;

@nogc nothrow:


// --- public types ------------------------------------------------------------

/// Result of executing a portable Mizu binary image in-process.
struct RunResult {
	bool ok = false; /// True when the binary decoded and halted without trapping.
	mizu.opcode.TrapCode trap = mizu.opcode.TrapCode.none; /// Non-zero trap code when execution trapped.
	const(char)[] errorMessage; /// Static diagnostic describing a decode or runtime trap failure, or empty on success.
	ulong returnValue = 0; /// Final contents of Mizu argument/return register `a0`.
}


// --- public API --------------------------------------------------------------

/// Returns true when `bytes` begins with a 16-byte `mizu.serialize.BinaryHeader` carrying the `"MIZU"` magic at offset 8.
///
/// Params:
///   bytes = Candidate binary image bytes.
///
/// Returns: True if `bytes` has a portable Mizu binary header.
/// Examples:
/// ---
/// static immutable ubyte[4] bad = [1, 2, 3, 4];
/// assert(!isPortableMizuBytes(bad[]));
/// ---
bool isPortableMizuBytes(const(ubyte)[] bytes) {
	return bytes.length >= mizu.serialize.BinaryHeader.sizeof
		&& bytes[8] == 'M' && bytes[9] == 'I' && bytes[10] == 'Z' && bytes[11] == 'U';
}

/// Decodes and runs portable Mizu binary bytes `bytes` in-process using the embedded Mizu VM.
///
/// Params:
///   bytes = Portable `.mizu` binary image (header, opcodes, zero terminator, trailing stack bytes).
///   deadlineNs = Optional monotonic nanosecond deadline (`0` disables timeout).
///
/// Returns: `RunResult` with `ok == true` on clean halt or trap/decode error details.
/// Examples:
/// ---
/// static immutable ubyte[4] bad = [0, 0, 0, 0];
/// const result = runPortableBytes(bad[]);
/// assert(!result.ok);
/// ---
RunResult runPortableBytes(const(ubyte)[] bytes, ulong deadlineNs = 0) @trusted {
	RunResult outcome;
	if (!isPortableMizuBytes(bytes)) {
		outcome.errorMessage = "not a portable Mizu binary image";
		return outcome;
	}
	auto decodedOpt = mizu.portable_format.fromPortable(bytes);
	if (decodedOpt.isNull) {
		outcome.errorMessage = "failed to decode Mizu binary (table hash or format mismatch)";
		return outcome;
	}
	auto loaded = decodedOpt.get;
	decodedOpt.nullify();
	scope(exit) mizu.portable_format.free(loaded);
	auto program = fp.dynarray.slice(loaded.program);
	if (program.length == 0) {
		outcome.errorMessage = "Mizu binary contains no instructions";
		return outcome;
	}
	mizu.opcode.setupEnvironment(loaded.environment, program);
	loaded.environment.errorHandler = &trapHandler;
	loaded.environment.deadline = deadlineNs;
	cast(void) mizu.opcode.startFromEnvironment(program, loaded.environment);
	if (loaded.environment.trap.code != mizu.opcode.TrapCode.none) {
		outcome.trap = loaded.environment.trap.code;
		outcome.errorMessage = loaded.environment.trap.message.length > 0
			? loaded.environment.trap.message : "Mizu program trapped";
		return outcome;
	}
	outcome.ok = true;
	outcome.returnValue = loaded.environment.memory[mizu.opcode.Registers.a(0)];
	return outcome;
}

/// Reads and executes a portable `.mizu` binary file at `path` in-process.
///
/// Params:
///   path = Filesystem path to the `.mizu` binary.
///   deadlineNs = Optional monotonic nanosecond deadline (`0` disables timeout).
///
/// Returns: `RunResult` describing execution status.
/// Examples:
/// ---
/// const result = runPortableFile("missing_for_doctest.mizu");
/// assert(!result.ok);
/// ---
RunResult runPortableFile(const(char)[] path, ulong deadlineNs = 0) @trusted {
	RunResult outcome;
	const readOpt = fp.io.readFile(path);
	if (readOpt.isNull) {
		outcome.errorMessage = "cannot read Mizu binary file";
		return outcome;
	}
	auto owned = cast(fp.string.String) readOpt.get;
	scope(exit) fp.string.free(owned);
	return runPortableBytes(cast(const(ubyte)[]) fp.string.slice(owned), deadlineNs);
}


// --- helpers -----------------------------------------------------------------

// wrapper: mizu.opcode.RegistersAndStack errorHandler protocol
private void trapHandler(ref mizu.opcode.RegistersAndStack, mizu.opcode.Trap) @trusted {
}


// --- tests -------------------------------------------------------------------

@system unittest { // Portable Mizu binary round-trips and executes in-process
	static immutable mizu.opcode.Opcode[2] program = [
		mizu.opcode.setImmediate(mizu.opcode.Opcode(&mizu.instructions.core.loadImmediate, mizu.opcode.Registers.a(0)), 42),
		mizu.opcode.Opcode(&mizu.instructions.core.halt),
	];
	auto blobOpt = mizu.portable_format.toPortable(program[]);
	assert(!blobOpt.isNull, "serializes portable Mizu program");
	auto blob = blobOpt.get;
	blobOpt.nullify();
	scope(exit) fp.dynarray.free(blob);
	assert(isPortableMizuBytes(fp.dynarray.slice(blob)), "recognizes Mizu portable magic");
	const ran = runPortableBytes(fp.dynarray.slice(blob));
	assert(ran.ok, "portable Mizu binary executes cleanly");
	assert(ran.returnValue == 42, "captures a0 return value == 42");
}
