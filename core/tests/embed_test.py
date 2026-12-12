#!/usr/bin/env python3
"""Builds `libdoir_core` (static, shared, and optionally WASI) and runs strict C99 `examples/embed_host.c` across Mizu JIT, Core JIT, and `wasm32-wasip1`.

Usage:
  tests/embed_test.py [--no-build] [--wasi] [--release]
"""
import argparse
import os
import shutil
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BIN_DIR = os.path.join(ROOT, "bin")
WASI_DIR = os.path.join(BIN_DIR, "wasi")
WASI_SDK = os.path.join(BIN_DIR, "wasi-sdk")
EXAMPLE = os.path.join(ROOT, "examples", "embed_host.c")
INCLUDE = os.path.join(ROOT, "include")


def find_c_compiler():
	"""Returns an available native C99 compiler (`cc`, `clang`, or `gcc`)."""
	for candidate in (os.environ.get("CC"), "cc", "clang", "gcc"):
		if candidate and shutil.which(candidate):
			return candidate
	sys.exit("embed_test: no C compiler found (checked CC, cc, clang, gcc)")


def run_checked(command, cwd=ROOT, env=None):
	"""Runs `command`, raising on failure."""
	print("  $", " ".join(command), flush=True)
	subprocess.run(command, cwd=cwd, env=env, check=True)


def run_native(release, no_build):
	"""Builds static and shared `libdoir_core`, compiles `embed_host.c` with strict C99 flags, and runs Mizu + Core JIT tiers."""
	if not no_build:
		build_cmd = [sys.executable, os.path.join(ROOT, "tools", "build_capi.py"), "--all"]
		if release:
			build_cmd.append("--release")
		run_checked(build_cmd)

	cc = find_c_compiler()
	suffix = "-release" if release else ""
	static_lib = os.path.join(BIN_DIR, f"libdoir_core{suffix}.a")
	shared_ext = ".dylib" if sys.platform == "darwin" else ".so"
	shared_lib = os.path.join(BIN_DIR, f"libdoir_core{suffix}{shared_ext}")

	static_exe = os.path.join(BIN_DIR, "embed_host_static")
	shared_exe = os.path.join(BIN_DIR, "embed_host_shared")
	cflags = ["-std=c99", "-Wall", "-Wextra", "-Werror", "-pedantic", "-O2", f"-I{INCLUDE}"]
	sys_libs = ["-lffi", "-lpthread", "-lm"]
	if sys.platform.startswith("linux"):
		sys_libs.append("-ldl")

	run_checked([cc, *cflags, EXAMPLE, static_lib, *sys_libs, "-o", static_exe])
	run_checked([static_exe, "--tier=mizu", "--prelude-dir=.."])
	run_checked([static_exe, "--tier=core", "--prelude-dir=.."])

	rpath_flag = f"-Wl,-rpath,{BIN_DIR}"
	run_checked([cc, *cflags, EXAMPLE, shared_lib, rpath_flag, "-lm", "-o", shared_exe])
	run_checked([shared_exe, "--tier=mizu", "--prelude-dir=.."])
	run_checked([shared_exe, "--tier=core", "--prelude-dir=.."])


def run_wasi(release, no_build):
	"""Builds `bin/wasi/libdoir_core.a`, compiles `embed_host.c` with Clang for `wasm32-wasip1`, links with `wasm-ld`, and executes under Node."""
	clang = shutil.which("clang")
	wasm_ld = os.environ.get("WASM_LD") or shutil.which("wasm-ld")
	node = shutil.which("node")
	if not (clang and wasm_ld and node):
		sys.exit("embed_test --wasi: requires clang, wasm-ld, and node on PATH")

	sys.path.insert(0, os.path.join(ROOT, "tools"))
	import wasi as wasi_tool

	sysroot = os.environ.get("WASI_SYSROOT") or wasi_tool.fetch(f"wasi-sysroot-{wasi_tool.sdk_version}.0")
	builtins = os.environ.get("WASI_BUILTINS") or os.path.join(
		wasi_tool.fetch(f"libclang_rt-{wasi_tool.sdk_version}.0"),
		"wasm32-unknown-wasip1",
		"libclang_rt.builtins.a",
	)
	libs = os.path.join(sysroot, "lib", "wasm32-wasip1")

	if not no_build:
		build_cmd = [sys.executable, os.path.join(ROOT, "tools", "build_capi.py"), "--wasi"]
		if release:
			build_cmd.append("--release")
		run_checked(build_cmd)

	os.makedirs(WASI_DIR, exist_ok=True)
	wasi_lib = os.path.join(WASI_DIR, "libdoir_core-release.a" if release else "libdoir_core.a")
	host_obj = os.path.join(WASI_DIR, "embed_host.o")
	host_wasm = os.path.join(WASI_DIR, "embed_host.wasm")
	runner_mjs = os.path.join(WASI_DIR, "run_embed_host.mjs")

	run_checked([
		clang,
		"--target=wasm32-wasip1",
		f"--sysroot={sysroot}",
		"-std=c99",
		"-Wall",
		"-Wextra",
		"-Werror",
		"-pedantic",
		"-O2",
		f"-I{INCLUDE}",
		"-c",
		EXAMPLE,
		"-o",
		host_obj,
	])
	run_checked([
		wasm_ld,
		"-o",
		host_wasm,
		os.path.join(libs, "crt1-command.o"),
		host_obj,
		wasi_lib,
		f"-L{libs}",
		"-lc-printscan-long-double",
		"-lc",
		builtins,
		"-z",
		f"stack-size={wasi_tool.stack_size}",
	])

	runner_script = (
		'import { readFile } from "node:fs/promises";\n'
		'import { WASI } from "node:wasi";\n'
		'const wasi = new WASI({\n'
		'  version: "preview1",\n'
		'  args: ["embed_host.wasm", "--tier=mizu", "--prelude-dir=/prelude"],\n'
		'  preopens: { "/prelude": process.argv[3] },\n'
		'});\n'
		'const wasm = await WebAssembly.compile(await readFile(process.argv[2]));\n'
		'const instance = await WebAssembly.instantiate(wasm, wasi.getImportObject());\n'
		'wasi.start(instance);\n'
	)
	with open(runner_mjs, "w", encoding="utf-8") as handle:
		handle.write(runner_script)

	prelude_host_dir = os.path.dirname(ROOT)
	run_checked([node, runner_mjs, host_wasm, prelude_host_dir])


def main():
	"""Parses CLI options and runs native and/or WASI C99 embedding verification."""
	parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
	parser.add_argument("--no-build", action="store_true", help="skip rebuilding libdoir_core")
	parser.add_argument("--wasi", action="store_true", help="also compile and run embed_host.c under wasm32-wasip1")
	parser.add_argument("--wasi-only", action="store_true", help="run only the wasm32-wasip1 C99 embedding test")
	parser.add_argument("--release", action="store_true", help="test release-built libraries")
	parsed = parser.parse_args()

	if not parsed.wasi_only:
		run_native(parsed.release, parsed.no_build)
	if parsed.wasi or parsed.wasi_only:
		run_wasi(parsed.release, parsed.no_build)


if __name__ == "__main__":
	main()
