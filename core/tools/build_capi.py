#!/usr/bin/env python3
"""Builds self-contained C99 embedding libraries (`libdoir_core.a`, `libdoir_core.so`/`.dylib`/`.dll`, and `bin/wasi/libdoir_core.a`) from DOIRcore and all of its D dependencies.

Uses `dub describe` to gather every source file and import path across `doir-core`, `libecrs`, `libdiagnose`, `bc-threads`, `libfp`, and `mizu`, then compiles them in a single LDC invocation so C99 embedders link against one self-contained library with zero D dependency plumbing.

Usage:
  tools/build_capi.py --static [--release]
  tools/build_capi.py --shared [--release]
  tools/build_capi.py --all [--release]
  tools/build_capi.py --wasi [--threads] [--release]
"""
import argparse
import glob
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BIN_DIR = os.path.join(ROOT, "bin")
WASI_DIR = os.path.join(BIN_DIR, "wasi")
COMPILER = os.environ.get("DC", "ldc2")


def describe(*arguments):
	"""Runs `dub describe` on `capi-static` and returns non-empty output lines."""
	command = ["dub", "describe", *arguments, "-c", "capi-static", "--compiler=" + COMPILER]
	result = subprocess.run(command, cwd=ROOT, capture_output=True, text=True)
	if result.returncode != 0:
		sys.exit(result.stdout + result.stderr)
	return [line.strip() for line in result.stdout.splitlines() if line.strip()]


def collect_sources_and_imports():
	"""Returns `(sources, import_paths)` covering `doir-core` and all transitive D dependencies."""
	import_paths = describe("--import-paths")
	sources = describe("--data=source-files", "--data-list")
	listed = {os.path.abspath(source) for source in sources}
	for path in import_paths:
		try:
			outside = os.path.commonpath([ROOT, os.path.abspath(path)]) != ROOT
		except ValueError:
			outside = True
		if outside:
			for source in sorted(glob.glob(os.path.join(path, "**", "*.d"), recursive=True)):
				abs_src = os.path.abspath(source)
				if abs_src not in listed:
					listed.add(abs_src)
					sources.append(source)
	return sources, import_paths


def opt_flags(release):
	"""Returns LDC optimization/assertion flags for debug vs release library builds."""
	if release:
		return ["-O3", "-release", "-boundscheck=off"]
	return ["-O", "-d-debug"]


def shared_extension():
	"""Returns the host shared-library file extension."""
	if sys.platform == "darwin":
		return ".dylib"
	if os.name == "nt":
		return ".dll"
	return ".so"


def static_name(release):
	"""Returns the output path for `libdoir_core` static archive."""
	suffix = "-release" if release else ""
	if os.name == "nt":
		return os.path.join(BIN_DIR, f"doir_core{suffix}.lib")
	return os.path.join(BIN_DIR, f"libdoir_core{suffix}.a")


def shared_name(release):
	"""Returns the output path for `libdoir_core` shared library."""
	suffix = "-release" if release else ""
	prefix = "" if os.name == "nt" else "lib"
	return os.path.join(BIN_DIR, f"{prefix}doir_core{suffix}{shared_extension()}")


def build_static(sources, import_paths, release):
	"""Builds a self-contained static archive bundling DOIRcore and every D dependency."""
	os.makedirs(BIN_DIR, exist_ok=True)
	output = static_name(release)
	if os.path.exists(output):
		os.remove(output)
	command = [
		COMPILER,
		"-betterC",
		"-checkaction=C",
		"-lib",
		"-singleobj",
		*opt_flags(release),
		*("-I" + path for path in import_paths),
		"-of=" + output,
		*sources,
	]
	if os.name != "nt":
		command.insert(4, "-relocation-model=pic")
	subprocess.run(command, cwd=ROOT, check=True)
	print(output)
	return output


def build_shared(sources, import_paths, release):
	"""Builds a self-contained shared library exporting the `doir_core.h` C99 ABI."""
	os.makedirs(BIN_DIR, exist_ok=True)
	output = shared_name(release)
	command = [
		COMPILER,
		"-betterC",
		"-checkaction=C",
		"-shared",
		"-singleobj",
		*opt_flags(release),
		*("-I" + path for path in import_paths),
		"-of=" + output,
		*sources,
	]
	if os.name != "nt":
		command.insert(4, "-relocation-model=pic")
		command += ["-L-lffi", "-L-lpthread", "-L-lm"]
		if sys.platform.startswith("linux"):
			command.append("-L-ldl")
	subprocess.run(command, cwd=ROOT, check=True)
	print(output)
	return output


def build_wasi(sources, import_paths, threads, release):
	"""Builds a `wasm32-unknown-wasi` static archive `bin/wasi/libdoir_core.a` for C99 WASI embedders."""
	os.makedirs(WASI_DIR, exist_ok=True)
	output = os.path.join(WASI_DIR, "libdoir_core-release.a" if release else "libdoir_core.a")
	if os.path.exists(output):
		os.remove(output)
	features = "+tail-call,+atomics,+bulk-memory" if threads else "+tail-call"
	command = [
		COMPILER,
		"-mtriple=wasm32-unknown-wasi",
		"-mattr=" + features,
		"-betterC",
		"-checkaction=C",
		"-lib",
		"-singleobj",
		*opt_flags(release),
		*("-I" + path for path in import_paths),
		"-of=" + output,
		*sources,
	]
	subprocess.run(command, cwd=ROOT, check=True)
	print(output)
	return output


def main():
	"""Parses flags and builds the requested `libdoir_core` C99 embedding libraries."""
	parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
	parser.add_argument("--static", action="store_true", help="build static libdoir_core.a")
	parser.add_argument("--shared", action="store_true", help="build shared libdoir_core.so/.dylib/.dll")
	parser.add_argument("--all", action="store_true", help="build both static and shared native libraries")
	parser.add_argument("--wasi", action="store_true", help="build wasm32-unknown-wasi libdoir_core.a")
	parser.add_argument("--threads", action="store_true", help="enable wasm atomics/threads for --wasi")
	parser.add_argument("--release", action="store_true", help="build with -O3 -release -boundscheck=off")
	parsed = parser.parse_args()

	if not (parsed.static or parsed.shared or parsed.all or parsed.wasi):
		parsed.all = True
	sources, import_paths = collect_sources_and_imports()
	if parsed.static or parsed.all:
		build_static(sources, import_paths, parsed.release)
	if parsed.shared or parsed.all:
		build_shared(sources, import_paths, parsed.release)
	if parsed.wasi:
		build_wasi(sources, import_paths, parsed.threads, parsed.release)


if __name__ == "__main__":
	main()
