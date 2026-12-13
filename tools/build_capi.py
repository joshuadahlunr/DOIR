#!/usr/bin/env python3
"""Builds self-contained C99 Full JIT embedding libraries (`libdoir.a` and `libdoir.so`/`.dylib`/`.dll`) bundling DOIR, DOIRcore, and all D dependencies (excluding CLI `main.d`, LSP, and `bc-fetch`).

Usage:
  tools/build_capi.py --static [--release]
  tools/build_capi.py --shared [--release]
  tools/build_capi.py --all [--release]
"""
import argparse
import glob
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BIN_DIR = os.path.join(ROOT, "bin")
COMPILER = os.environ.get("DC", "ldc2")


def describe(*arguments):
	"""Runs `dub describe` on `capi-static` and returns non-empty output lines."""
	command = ["dub", "describe", *arguments, "-c", "capi-static", "--compiler=" + COMPILER]
	result = subprocess.run(command, cwd=ROOT, capture_output=True, text=True)
	if result.returncode != 0:
		sys.exit(result.stdout + result.stderr)
	return [line.strip() for line in result.stdout.splitlines() if line.strip()]


def is_excluded(path):
	"""Returns True for CLI, LSP, or `bc-fetch` sources not needed by `libdoir`."""
	normalized = path.replace("\\", "/")
	if normalized.endswith("/source/main.d"):
		return True
	if "/source/doir/lsp/" in normalized:
		return True
	if "/bc-fetch/" in normalized:
		return True
	return False


def collect_inputs():
	"""Returns `(sources, import_paths, string_import_paths)` for `libdoir` and transitive dependencies."""
	import_paths = [path for path in describe("--import-paths") if "/bc-fetch/" not in path.replace("\\", "/")]
	string_import_paths = describe("--data=string-import-paths", "--data-list")
	sources = [source for source in describe("--data=source-files", "--data-list") if not is_excluded(source)]
	listed = {os.path.abspath(source) for source in sources}
	for path in import_paths:
		abs_dir = os.path.abspath(path)
		for source in sorted(glob.glob(os.path.join(abs_dir, "**", "*.d"), recursive=True)):
			if is_excluded(source):
				continue
			abs_src = os.path.abspath(source)
			if abs_src not in listed:
				listed.add(abs_src)
				sources.append(source)
	return sources, import_paths, string_import_paths


def opt_flags(release):
	"""Returns LDC optimization/assertion flags for debug vs release builds."""
	if release:
		return ["-O3", "-release", "-boundscheck=off"]
	return ["-O", "-d-debug"]


def shared_extension():
	"""Returns the host shared-library extension."""
	if sys.platform == "darwin":
		return ".dylib"
	if os.name == "nt":
		return ".dll"
	return ".so"


def static_name(release):
	"""Returns output path for static `libdoir`."""
	suffix = "-release" if release else ""
	if os.name == "nt":
		return os.path.join(BIN_DIR, f"doir{suffix}.lib")
	return os.path.join(BIN_DIR, f"libdoir{suffix}.a")


def shared_name(release):
	"""Returns output path for shared `libdoir`."""
	suffix = "-release" if release else ""
	prefix = "" if os.name == "nt" else "lib"
	return os.path.join(BIN_DIR, f"{prefix}doir{suffix}{shared_extension()}")


def build_static(sources, import_paths, string_import_paths, release):
	"""Builds self-contained static `libdoir.a`."""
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
		*("-J" + path for path in string_import_paths),
		"-of=" + output,
		*sources,
	]
	if os.name != "nt":
		command.insert(4, "-relocation-model=pic")
	subprocess.run(command, cwd=ROOT, check=True)
	print(output)
	return output


def build_shared(sources, import_paths, string_import_paths, release):
	"""Builds self-contained shared `libdoir.so`/`.dylib`/`.dll`."""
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
		*("-J" + path for path in string_import_paths),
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


def main():
	"""Parses options and builds the requested `libdoir` C99 Full JIT libraries."""
	parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
	parser.add_argument("--static", action="store_true", help="build static libdoir.a")
	parser.add_argument("--shared", action="store_true", help="build shared libdoir.so/.dylib/.dll")
	parser.add_argument("--all", action="store_true", help="build both static and shared libraries")
	parser.add_argument("--release", action="store_true", help="build with -O3 -release -boundscheck=off")
	parsed = parser.parse_args()

	if not (parsed.static or parsed.shared or parsed.all):
		parsed.all = True
	sources, import_paths, string_import_paths = collect_inputs()
	if parsed.static or parsed.all:
		build_static(sources, import_paths, string_import_paths, parsed.release)
	if parsed.shared or parsed.all:
		build_shared(sources, import_paths, string_import_paths, parsed.release)


if __name__ == "__main__":
	main()
