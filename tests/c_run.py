#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["pe>=0.6"]
# ///
"""Builds and verifies portable ISO C11 backend programs (`architecture.c.doir` + `abi.c.doir` + `os.c.doir` + `format.c.doir`).

	uv run tests/c_run.py    # exits 1 on any failure

Compiles DOIR and DOIR+ programs into strict ISO C11, builds with the host C compiler under `-std=c11 -O2 -Wall -Wextra -Werror`, runs the resulting binaries, checks `.c`/`.h` library interop, and verifies `H-Det` byte-for-byte parity between native JIT and Mizu comptime hosts.
"""

import os
import pathlib
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
NATIVE_DIR = ROOT / "tests" / "native"
C_DIR = ROOT / "tests" / "c"
DOIR = ROOT / "bin" / ("doir.exe" if os.name == "nt" else "doir")
BACKENDS_C = C_DIR / "backends.c.doir"
BACKENDS_C_LIB = C_DIR / "backends.c_lib.doir"

sys.path.insert(0, str(ROOT / "tools"))
import doirp  # noqa: E402


def find_cc():
	"""Finds an available host ISO C11 compiler (`cc`, `gcc`, or `clang`)."""
	return shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")


def rewrite_backends_header(source_text, rel_backends):
	"""Replaces or prepends `// backends:` so a program compiles with the C11 backend."""
	lines = source_text.splitlines()
	if lines and lines[0].startswith("// backends:"):
		lines[0] = f"// backends: {rel_backends}"
	else:
		lines.insert(0, f"// backends: {rel_backends}")
	return "\n".join(lines) + "\n"


def build_to_c(source_text, anchor_dir, stem, out_dir, extra_args=(), backends_path=None):
	"""Writes a temporary `.doir` file in `anchor_dir` targeting `backends_path` and runs `bin/doir` into `out_dir`."""
	target_backends = backends_path if backends_path is not None else BACKENDS_C
	rel_backends = os.path.relpath(target_backends, anchor_dir).replace("\\", "/")
	wrapped = rewrite_backends_header(source_text, rel_backends)
	temp_src = anchor_dir / f".c_run_{stem}_{os.getpid()}.doir"
	try:
		temp_src.write_text(wrapped, encoding="utf-8")
		return subprocess.run(
			[str(DOIR), *extra_args, str(temp_src)],
			cwd=out_dir,
			capture_output=True,
			text=True,
			timeout=300,
		)
	finally:
		if temp_src.exists():
			temp_src.unlink()


def compile_c_strict(cc, c_files, out_bin, extra_flags=()):
	"""Compiles `c_files` with strict ISO C11 flags (`-std=c11 -O2 -Wall -Wextra -Werror`)."""
	cmd = [cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", *[str(f) for f in c_files], "-o", str(out_bin), *extra_flags, "-lm", "-lpthread"]
	return subprocess.run(cmd, capture_output=True, text=True, timeout=60)


def check_c_program(cc, name, expected_stdout, expected_code, extra_args=(), extra_link=()):
	"""Builds `tests/native/<name>` through the C11 backend, compiles strictly with `cc`, and executes it."""
	source_path = NATIVE_DIR / name
	source_text = source_path.read_text(encoding="utf-8")
	with tempfile.TemporaryDirectory() as directory:
		built = build_to_c(source_text, NATIVE_DIR, source_path.stem, directory, extra_args=extra_args)
		if built.returncode != 0:
			return [f"{name}: C11 emit failed (exit {built.returncode}): {built.stderr.strip()}"]
		c_path = pathlib.Path(directory) / "program.c"
		if not c_path.exists():
			return [f"{name}: C11 backend produced no `program.c` artifact"]
		if cc is None:
			return []
		bin_path = pathlib.Path(directory) / "program"
		compiled = compile_c_strict(cc, [c_path], bin_path, extra_flags=extra_link)
		if compiled.returncode != 0:
			return [f"{name}: strict C11 compile failed:\n{compiled.stderr.strip()}"]
		ran = subprocess.run([str(bin_path)], capture_output=True, text=True, timeout=30)
		problems = []
		if ran.stdout != expected_stdout:
			problems.append(f"{name}: stdout was {ran.stdout!r}, expected {expected_stdout!r}")
		if ran.returncode != expected_code:
			problems.append(f"{name}: exit code was {ran.returncode}, expected {expected_code}")
		return problems


def check_sysv_abi_c(cc):
	"""Compiles `sysv_abi.doir` through C11 and links against `libsysv_abi_test.so` compiled from `sysv_abi_helper.c`."""
	source_path = NATIVE_DIR / "sysv_abi.doir"
	helper_c = NATIVE_DIR / "sysv_abi_helper.c"
	with tempfile.TemporaryDirectory() as directory:
		built = build_to_c(source_path.read_text(encoding="utf-8"), NATIVE_DIR, "sysv_abi", directory)
		if built.returncode != 0:
			return [f"sysv_abi.doir: C11 emit failed (exit {built.returncode}): {built.stderr.strip()}"]
		c_path = pathlib.Path(directory) / "program.c"
		if not c_path.exists():
			return ["sysv_abi.doir: C11 backend produced no `program.c` artifact"]
		if cc is None:
			return []
		so_path = pathlib.Path(directory) / "libsysv_abi_test.so"
		comp_so = subprocess.run([cc, "-shared", "-fPIC", "-O2", str(helper_c), "-o", str(so_path)], capture_output=True, text=True, timeout=30)
		if comp_so.returncode != 0:
			return [f"sysv_abi.doir: failed to compile `sysv_abi_helper.c`: {comp_so.stderr.strip()}"]
		bin_path = pathlib.Path(directory) / "program"
		compiled = compile_c_strict(cc, [c_path], bin_path, extra_flags=(str(so_path), f"-Wl,-rpath,{directory}"))
		if compiled.returncode != 0:
			return [f"sysv_abi.doir: strict C11 compile/link failed:\n{compiled.stderr.strip()}"]
		ran = subprocess.run([str(bin_path)], capture_output=True, text=True, timeout=30)
		if ran.stdout != "sysv_abi ok\n" or ran.returncode != 0:
			return [f"sysv_abi.doir: ran with exit {ran.returncode}, stdout={ran.stdout!r}"]
		return []


def check_doirp_to_c(cc):
	"""Runs the end-to-end DOIR+ -> DOIR -> C11 -> native binary pipeline on `doirp_features.doirp` and checks `#line` directives."""
	source_path = NATIVE_DIR / "doirp_features.doirp"
	lowered = doirp.preprocess(source_path.read_text(encoding="utf-8"), filename=str(source_path))
	with tempfile.TemporaryDirectory() as directory:
		built = build_to_c(lowered, NATIVE_DIR, "doirp_features", directory)
		if built.returncode != 0:
			return [f"doirp_features.doirp: C11 emit failed (exit {built.returncode}): {built.stderr.strip()}"]
		c_path = pathlib.Path(directory) / "program.c"
		if not c_path.exists():
			return ["doirp_features.doirp: C11 backend produced no `program.c` artifact"]
		c_text = c_path.read_text(encoding="utf-8")
		if '#line ' not in c_text or 'doirp_features.doirp"' not in c_text:
			return ["doirp_features.doirp: generated C11 is missing `#line` directives pointing to `doirp_features.doirp`"]
		if cc is None:
			return []
		bin_path = pathlib.Path(directory) / "program"
		compiled = compile_c_strict(cc, [c_path], bin_path)
		if compiled.returncode != 0:
			return [f"doirp_features.doirp: strict C11 compile failed:\n{compiled.stderr.strip()}"]
		ran = subprocess.run([str(bin_path)], capture_output=True, text=True, timeout=30)
		if ran.stdout != "doirp ok\n" or ran.returncode != 0:
			return [f"doirp_features.doirp: ran with exit {ran.returncode}, stdout={ran.stdout!r}"]
		return []


def check_c_library_and_header(cc):
	"""Builds `build_lib.doir` via `compiler.build.native_library` with `backends.c_lib.doir`, emitting `.c` and `.h`, then links from a C11 caller."""
	script_text = (
		"// backends: backends.c_lib.doir\n"
		'lib_src : compiler.byte_pointer = "../native/build_lib.doir"\n'
		'c_out : compiler.byte_pointer = "doir_lib.c"\n'
		"_ : compiler.pointer_sized = compiler.build.native_library(lib_src, targets.c11, c_out)\n"
	)
	caller_c = (
		'#include <stdio.h>\n'
		'#include "doir_lib.h"\n'
		'uint64_t weak_hook(uint64_t x) { return x + 100ULL; }\n'
		'int main(void) {\n'
		'\tuint64_t a = used_add(10ULL, 5ULL);\n'
		'\tuint64_t b = weak_hook(7ULL);\n'
		'\tuint64_t c = hidden_helper(3ULL);\n'
		'\tuint64_t d = comdat_fn(4ULL);\n'
		'\tuint64_t e = versioned_api(8ULL);\n'
		'\tif (a != 32ULL || b != 107ULL || c != 13ULL || d != 20ULL || e != 50ULL) {\n'
		'\t\tprintf("mismatch: %llu %llu %llu %llu %llu\\n", (unsigned long long)a, (unsigned long long)b, (unsigned long long)c, (unsigned long long)d, (unsigned long long)e);\n'
		'\t\treturn 1;\n'
		'\t}\n'
		'\tputs("c_lib ok");\n'
		'\treturn 0;\n'
		'}\n'
	)
	with tempfile.TemporaryDirectory() as directory:
		built = build_to_c(script_text, C_DIR, "build_c_lib", directory, backends_path=BACKENDS_C_LIB)
		if built.returncode != 0:
			return [f"c_lib: build failed (exit {built.returncode}): {built.stderr.strip()}"]
		c_path = pathlib.Path(directory) / "doir_lib.c"
		h_path = pathlib.Path(directory) / "doir_lib.h"
		if not c_path.exists() or not h_path.exists():
			return ["c_lib: expected both `doir_lib.c` and `doir_lib.h` artifacts"]
		c_text = c_path.read_text(encoding="utf-8")
		if "int main(" in c_text:
			return ["c_lib: library build unexpectedly emitted `main()`"]
		h_text = h_path.read_text(encoding="utf-8")
		for expected in ("extern uint64_t used_add(", "extern uint64_t weak_hook(", "extern uint64_t versioned_api("):
			if expected not in h_text:
				return [f"c_lib: generated header missing `{expected}`:\n{h_text}"]
		if cc is None:
			return []
		caller_path = pathlib.Path(directory) / "caller.c"
		caller_path.write_text(caller_c, encoding="utf-8")
		bin_path = pathlib.Path(directory) / "caller"
		compiled = compile_c_strict(cc, [caller_path, c_path], bin_path, extra_flags=(f"-I{directory}",))
		if compiled.returncode != 0:
			return [f"c_lib: strict C11 compile/link failed:\n{compiled.stderr.strip()}"]
		ran = subprocess.run([str(bin_path)], capture_output=True, text=True, timeout=30)
		if ran.stdout != "c_lib ok\n" or ran.returncode != 0:
			return [f"c_lib: caller exited {ran.returncode}, stdout={ran.stdout!r}"]
		return []


def check_c_extern_globals(cc):
	"""Builds `extern_globals_lib.doir` via the C11 library backend and links it with `extern_globals_host.c`."""
	script_text = (
		"// backends: backends.c_lib.doir\n"
		'lib_src : compiler.byte_pointer = "../native/extern_globals_lib.doir"\n'
		'c_out : compiler.byte_pointer = "doir_lib.c"\n'
		"_ : compiler.pointer_sized = compiler.build.native_library(lib_src, targets.c11, c_out)\n"
	)
	with tempfile.TemporaryDirectory() as directory:
		built = build_to_c(script_text, C_DIR, "build_c_ext_globals", directory, backends_path=BACKENDS_C_LIB)
		if built.returncode != 0:
			return [f"c_extern_globals: build failed (exit {built.returncode}): {built.stderr.strip()}"]
		c_path = pathlib.Path(directory) / "doir_lib.c"
		h_path = pathlib.Path(directory) / "doir_lib.h"
		if not c_path.exists() or not h_path.exists():
			return ["c_extern_globals: expected both `doir_lib.c` and `doir_lib.h` artifacts"]
		h_text = h_path.read_text(encoding="utf-8")
		for expected in ("extern uint8_t doir_global[4];", "extern const uint8_t doir_ro[4];", "extern _Thread_local uint8_t doir_tls[4];"):
			if expected not in h_text:
				return [f"c_extern_globals: generated header missing `{expected}`:\n{h_text}"]
		if cc is None:
			return []
		bin_path = pathlib.Path(directory) / "extern_globals_c"
		compiled = compile_c_strict(cc, [NATIVE_DIR / "extern_globals_host.c", c_path], bin_path)
		if compiled.returncode != 0:
			return [f"c_extern_globals: strict C11 compile/link failed:\n{compiled.stderr.strip()}"]
		ran = subprocess.run([str(bin_path)], capture_output=True, text=True, timeout=30)
		if ran.stdout != "extern_globals ok\n" or ran.returncode != 0:
			return [f"c_extern_globals: exited {ran.returncode}, stdout={ran.stdout!r}"]
		return []


def check_c_static_relocs(cc):
	"""Verifies C11 static data relocations for both standalone executable (`H-Det` jit vs mizu) and mixed-C library interop."""
	app_src = (NATIVE_DIR / "static_relocs.doir").read_text(encoding="utf-8")
	outputs = {}
	for host in ("jit", "mizu"):
		with tempfile.TemporaryDirectory() as directory:
			built = build_to_c(app_src, NATIVE_DIR, "static_relocs_app", directory, extra_args=(f"--comptime-host={host}",))
			if built.returncode != 0:
				return [f"c_static_relocs/{host}: build failed (exit {built.returncode}): {built.stderr.strip()}"]
			c_path = pathlib.Path(directory) / "program.c"
			if not c_path.exists():
				return [f"c_static_relocs/{host}: missing `program.c` artifact"]
			outputs[host] = c_path.read_bytes()
			if host == "jit" and cc is not None:
				bin_path = pathlib.Path(directory) / "static_relocs_c"
				compiled = compile_c_strict(cc, [c_path], bin_path)
				if compiled.returncode != 0:
					return [f"c_static_relocs app: strict C11 compile failed:\n{compiled.stderr.strip()}"]
				ran = subprocess.run([str(bin_path)], capture_output=True, text=True, timeout=30)
				if ran.returncode != 0:
					return [f"c_static_relocs app: exited {ran.returncode}, expected 0"]
	if outputs["jit"] != outputs["mizu"]:
		return ["c_static_relocs: `H-Det` mismatch between jit and mizu C11 outputs"]
	script_text = (
		'lib_src : compiler.byte_pointer = "../native/static_relocs_lib.doir"\n'
		'c_out : compiler.byte_pointer = "doir_lib.c"\n'
		"_ : compiler.pointer_sized = compiler.build.native_library(lib_src, targets.c11, c_out)\n"
	)
	with tempfile.TemporaryDirectory() as directory:
		built = build_to_c(script_text, C_DIR, "build_c_static_relocs", directory, backends_path=BACKENDS_C_LIB)
		if built.returncode != 0:
			return [f"c_static_relocs lib: build failed (exit {built.returncode}): {built.stderr.strip()}"]
		c_path = pathlib.Path(directory) / "doir_lib.c"
		h_path = pathlib.Path(directory) / "doir_lib.h"
		if not c_path.exists() or not h_path.exists():
			return ["c_static_relocs lib: expected both `doir_lib.c` and `doir_lib.h` artifacts"]
		if cc is not None:
			bin_path = pathlib.Path(directory) / "static_relocs_lib_c"
			compiled = compile_c_strict(cc, [NATIVE_DIR / "static_relocs_host.c", c_path], bin_path)
			if compiled.returncode != 0:
				return [f"c_static_relocs lib: strict C11 compile/link failed:\n{compiled.stderr.strip()}"]
			ran = subprocess.run([str(bin_path)], capture_output=True, text=True, timeout=30)
			if ran.returncode != 0:
				return [f"c_static_relocs lib: exited {ran.returncode}, stderr={ran.stderr!r}"]
	return []


def check_c_variadic(cc):
	"""Verifies C11 `runtime_variadic` executable (`H-Det` jit vs mizu) and mixed-C library + `.h` header interop."""
	app_src = (NATIVE_DIR / "variadic.doir").read_text(encoding="utf-8")
	outputs = {}
	for host in ("jit", "mizu"):
		with tempfile.TemporaryDirectory() as directory:
			built = build_to_c(app_src, NATIVE_DIR, "variadic_app", directory, extra_args=(f"--comptime-host={host}",))
			if built.returncode != 0:
				return [f"c_variadic/{host}: build failed (exit {built.returncode}): {built.stderr.strip()}"]
			c_path = pathlib.Path(directory) / "program.c"
			if not c_path.exists():
				return [f"c_variadic/{host}: missing `program.c` artifact"]
			outputs[host] = c_path.read_bytes()
			if host == "jit" and cc is not None:
				bin_path = pathlib.Path(directory) / "variadic_c"
				compiled = compile_c_strict(cc, [c_path], bin_path)
				if compiled.returncode != 0:
					return [f"c_variadic app: strict C11 compile failed:\n{compiled.stderr.strip()}"]
				ran = subprocess.run([str(bin_path)], capture_output=True, text=True, timeout=30)
				if ran.returncode != 0 or ran.stdout != "variadic ok\n":
					return [f"c_variadic app: exited {ran.returncode}, stdout={ran.stdout!r}"]
	if outputs["jit"] != outputs["mizu"]:
		return ["c_variadic: `H-Det` mismatch between jit and mizu C11 outputs"]
	script_text = (
		'lib_src : compiler.byte_pointer = "../native/variadic_lib.doir"\n'
		'c_out : compiler.byte_pointer = "doir_lib.c"\n'
		"_ : compiler.pointer_sized = compiler.build.native_library(lib_src, targets.c11, c_out)\n"
	)
	with tempfile.TemporaryDirectory() as directory:
		built = build_to_c(script_text, C_DIR, "build_c_variadic", directory, backends_path=BACKENDS_C_LIB)
		if built.returncode != 0:
			return [f"c_variadic lib: build failed (exit {built.returncode}): {built.stderr.strip()}"]
		c_path = pathlib.Path(directory) / "doir_lib.c"
		h_path = pathlib.Path(directory) / "doir_lib.h"
		if not c_path.exists() or not h_path.exists():
			return ["c_variadic lib: expected both `doir_lib.c` and `doir_lib.h` artifacts"]
		h_text = h_path.read_text(encoding="utf-8")
		for expected in ("#include <stdarg.h>", "extern int64_t doir_var_sum(int32_t, ...);", "extern int64_t doir_var_mix(int32_t, ...);", "extern int32_t doir_var_vfmt(void *, uint64_t, void *, ...);"):
			if expected not in h_text:
				return [f"c_variadic lib: generated header missing `{expected}`:\n{h_text}"]
		if cc is not None:
			bin_path = pathlib.Path(directory) / "variadic_lib_c"
			compiled = compile_c_strict(cc, [NATIVE_DIR / "variadic_host.c", c_path], bin_path)
			if compiled.returncode != 0:
				return [f"c_variadic lib: strict C11 compile/link failed:\n{compiled.stderr.strip()}"]
			ran = subprocess.run([str(bin_path)], capture_output=True, text=True, timeout=30)
			if ran.returncode != 0 or ran.stdout != "variadic_host ok\n":
				return [f"c_variadic lib: exited {ran.returncode}, stdout={ran.stdout!r}, stderr={ran.stderr!r}"]
	return []


def check_c_wide_numbers(cc):
	"""Verifies C11 `u128`/`i128`/`f80`/`_Complex` executable (`H-Det` jit vs mizu) and mixed-C library + `.h` header interop."""
	app_src = (NATIVE_DIR / "wide_numbers.doir").read_text(encoding="utf-8")
	outputs = {}
	for host in ("jit", "mizu"):
		with tempfile.TemporaryDirectory() as directory:
			built = build_to_c(app_src, NATIVE_DIR, "wide_numbers_app", directory, extra_args=(f"--comptime-host={host}",))
			if built.returncode != 0:
				return [f"c_wide_numbers/{host}: build failed (exit {built.returncode}): {built.stderr.strip()}"]
			c_path = pathlib.Path(directory) / "program.c"
			if not c_path.exists():
				return [f"c_wide_numbers/{host}: missing `program.c` artifact"]
			outputs[host] = c_path.read_bytes()
			if host == "jit" and cc is not None:
				bin_path = pathlib.Path(directory) / "wide_numbers_c"
				compiled = compile_c_strict(cc, [c_path], bin_path)
				if compiled.returncode != 0:
					return [f"c_wide_numbers app: strict C11 compile failed:\n{compiled.stderr.strip()}"]
				ran = subprocess.run([str(bin_path)], capture_output=True, text=True, timeout=30)
				if ran.returncode != 0 or ran.stdout != "wide_numbers ok\n":
					return [f"c_wide_numbers app: exited {ran.returncode}, stdout={ran.stdout!r}"]
	if outputs["jit"] != outputs["mizu"]:
		return ["c_wide_numbers: `H-Det` mismatch between jit and mizu C11 outputs"]
	script_text = (
		'lib_src : compiler.byte_pointer = "../native/wide_abi_lib.doir"\n'
		'c_out : compiler.byte_pointer = "doir_lib.c"\n'
		"_ : compiler.pointer_sized = compiler.build.native_library(lib_src, targets.c11, c_out)\n"
	)
	with tempfile.TemporaryDirectory() as directory:
		built = build_to_c(script_text, C_DIR, "build_c_wide_abi", directory, backends_path=BACKENDS_C_LIB)
		if built.returncode != 0:
			return [f"c_wide_abi lib: build failed (exit {built.returncode}): {built.stderr.strip()}"]
		c_path = pathlib.Path(directory) / "doir_lib.c"
		h_path = pathlib.Path(directory) / "doir_lib.h"
		if not c_path.exists() or not h_path.exists():
			return ["c_wide_abi lib: expected both `doir_lib.c` and `doir_lib.h` artifacts"]
		h_text = h_path.read_text(encoding="utf-8")
		for expected in ("doir_u128 doir_add_u128", "long double doir_fma_f80", "long double _Complex doir_complex_ld_add", "double _Complex doir_complex_f64_mul"):
			if expected not in h_text:
				return [f"c_wide_abi lib: generated header missing `{expected}`:\n{h_text}"]
		if cc is not None:
			bin_path = pathlib.Path(directory) / "wide_abi_lib_c"
			compiled = compile_c_strict(cc, [NATIVE_DIR / "wide_abi_host.c", c_path], bin_path)
			if compiled.returncode != 0:
				return [f"c_wide_abi lib: strict C11 compile/link failed:\n{compiled.stderr.strip()}"]
			ran = subprocess.run([str(bin_path)], capture_output=True, text=True, timeout=30)
			if ran.returncode != 0 or ran.stdout != "wide_abi_host ok\n":
				return [f"c_wide_abi lib: exited {ran.returncode}, stdout={ran.stdout!r}, stderr={ran.stderr!r}"]
	return []


def check_hdet_parity():
	"""Verifies `--comptime-host=jit` and `--comptime-host=mizu` emit byte-identical C11 output (`H-Det`)."""
	source_text = (NATIVE_DIR / "compute.doir").read_text(encoding="utf-8")
	outputs = {}
	for host in ("jit", "mizu"):
		with tempfile.TemporaryDirectory() as directory:
			built = build_to_c(source_text, NATIVE_DIR, "hdet", directory, extra_args=(f"--comptime-host={host}",))
			if built.returncode != 0:
				return [f"hdet/{host}: build failed (exit {built.returncode}): {built.stderr.strip()}"]
			c_path = pathlib.Path(directory) / "program.c"
			if not c_path.exists():
				return [f"hdet/{host}: missing `program.c` artifact"]
			outputs[host] = c_path.read_bytes()
	if outputs["jit"] != outputs["mizu"]:
		return [f"hdet parity: jit ({len(outputs['jit'])}B) and mizu ({len(outputs['mizu'])}B) C11 outputs differ"]
	return []


def main():
	"""Runs every C11 backend verification check and prints a summary; exits 1 on any failure."""
	if not DOIR.exists():
		print(f"c_run: {DOIR} is missing; build it with `dub build --config=doir --compiler=ldc2`", file=sys.stderr)
		return 1
	cc = find_cc()
	checks = [
		("hello.doir", lambda: check_c_program(cc, "hello.doir", "hello from DOIR\n", 42)),
		("calls.doir", lambda: check_c_program(cc, "calls.doir", "calls ok\n", 209)),
		("compute.doir", lambda: check_c_program(cc, "compute.doir", "compute ok\n", 134)),
		("imports.doir", lambda: check_c_program(cc, "imports.doir", "imports ok\n", 190)),
		("defer.doir", lambda: check_c_program(cc, "defer.doir", "defer ok\n", 0)),
		("stack_fat_loops.doir", lambda: check_c_program(cc, "stack_fat_loops.doir", "stack_fat_loops ok\n", 0)),
		("move_and_project.doir", lambda: check_c_program(cc, "move_and_project.doir", "move_and_project ok\n", 0)),
		("lowlevel_primitives.doir", lambda: check_c_program(cc, "lowlevel_primitives.doir", "lowlevel_primitives ok\n", 0)),
		("custom_sections.doir", lambda: check_c_program(cc, "custom_sections.doir", "custom_sections ok\n", 0)),
		("optimize.doir", lambda: check_c_program(cc, "optimize.doir", "optimize ok\n", 0)),
		("fp_tail.doir", lambda: check_c_program(cc, "fp_tail.doir", "fp_tail ok\n", 0)),
		("atomics.doir", lambda: check_c_program(cc, "atomics.doir", "atomics ok\n", 0)),
		("tls.doir", lambda: check_c_program(cc, "tls.doir", "tls ok\n", 0)),
		("align.doir", lambda: check_c_program(cc, "align.doir", "align ok\n", 0)),
		("compiles.doir", lambda: check_c_program(cc, "compiles.doir", "compiles ok\n", 0)),
		("extern_libc_stdout.doir", lambda: check_c_program(cc, "extern_libc_stdout.doir", "stdout ok\n", 0)),
		("C11 extern globals + TLS interop", lambda: check_c_extern_globals(cc)),
		("C11 static relocations + H-Det", lambda: check_c_static_relocs(cc)),
		("C11 runtime_variadic + H-Det", lambda: check_c_variadic(cc)),
		("C11 wide u128/i128/f80/_Complex + H-Det", lambda: check_c_wide_numbers(cc)),
		("multipath_lib.doir", lambda: check_c_program(cc, "multipath_lib.doir", "multipath ok\n", 0, extra_link=("-ldl",))),
		("sysv_abi.doir", lambda: check_sysv_abi_c(cc)),
		("simd.doir", lambda: check_c_program(cc, "simd.doir", "simd ok\n", 42, extra_args=("--comptime-timeout", "240"))),
		("doirp_features.doirp -> C11", lambda: check_doirp_to_c(cc)),
		("C11 library + header interop", lambda: check_c_library_and_header(cc)),
		("H-Det jit vs mizu parity", check_hdet_parity),
	]
	failed = 0
	for label, run_check in checks:
		problems = run_check()
		if problems:
			failed += 1
			for problem in problems:
				print(problem)
	mode = f"emitted, compiled with {cc} -std=c11 -O2 -Wall -Wextra -Werror, and executed" if cc else "emitted (no host C compiler found)"
	print(f"c_run: {len(checks) - failed}/{len(checks)} C11 checks passed ({mode})")
	return 1 if failed else 0


if __name__ == "__main__":
	sys.exit(main())
