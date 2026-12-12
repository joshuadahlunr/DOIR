#!/usr/bin/env python3
"""Builds `libdoir` (static and shared) and runs strict C99 `examples/full_embed_host.c` against **Full JIT** (`<doir.h>`).

Usage:
  tests/embed_full_test.py [--no-build] [--release]
"""
import argparse
import os
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BIN_DIR = os.path.join(ROOT, "bin")
EXAMPLE = os.path.join(ROOT, "examples", "full_embed_host.c")
INCLUDE = os.path.join(ROOT, "include")
CORE_INCLUDE = os.path.join(ROOT, "core", "include")


def find_c_compiler():
	"""Returns an available native C99 compiler."""
	for candidate in (os.environ.get("CC"), "cc", "clang", "gcc"):
		if candidate and shutil.which(candidate):
			return candidate
	sys.exit("embed_full_test: no C compiler found (checked CC, cc, clang, gcc)")


def run_checked(command, cwd=ROOT):
	"""Runs `command`, raising on failure."""
	print("  $", " ".join(command), flush=True)
	subprocess.run(command, cwd=cwd, check=True)


def main():
	"""Builds `libdoir` and compiles/executes `full_embed_host.c` statically and dynamically."""
	parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
	parser.add_argument("--no-build", action="store_true", help="skip rebuilding libdoir")
	parser.add_argument("--release", action="store_true", help="test release-built libraries")
	parsed = parser.parse_args()

	if not parsed.no_build:
		build_cmd = [sys.executable, os.path.join(ROOT, "tools", "build_capi.py"), "--all"]
		if parsed.release:
			build_cmd.append("--release")
		run_checked(build_cmd)

	cc = find_c_compiler()
	suffix = "-release" if parsed.release else ""
	static_lib = os.path.join(BIN_DIR, f"libdoir{suffix}.a")
	shared_ext = ".dylib" if sys.platform == "darwin" else ".so"
	shared_lib = os.path.join(BIN_DIR, f"libdoir{suffix}{shared_ext}")

	static_exe = os.path.join(BIN_DIR, "full_embed_host_static")
	shared_exe = os.path.join(BIN_DIR, "full_embed_host_shared")
	cflags = [
		"-std=c99",
		"-Wall",
		"-Wextra",
		"-Werror",
		"-pedantic",
		"-O2",
		f"-I{INCLUDE}",
		f"-I{CORE_INCLUDE}",
	]
	sys_libs = ["-lffi", "-lpthread", "-lm"]
	if sys.platform.startswith("linux"):
		sys_libs.append("-ldl")

	with tempfile.TemporaryDirectory(prefix="doir-embed-cache-") as cache_dir:
		run_checked([cc, *cflags, EXAMPLE, static_lib, *sys_libs, "-o", static_exe])
		run_checked([static_exe, "--prelude-dir=.", f"--module-root={cache_dir}"])

		rpath_flag = f"-Wl,-rpath,{BIN_DIR}"
		run_checked([cc, *cflags, EXAMPLE, shared_lib, rpath_flag, "-lm", "-o", shared_exe])
		run_checked([shared_exe, "--prelude-dir=.", f"--module-root={cache_dir}"])


if __name__ == "__main__":
	main()
