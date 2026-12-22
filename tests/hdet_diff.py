#!/usr/bin/env python3
"""Differential determinism check comparing `--comptime-host=jit` and `--comptime-host=mizu` (`roadmap.md` Phase 10, `H-Det`).

Compares native `x64` DOIR-backend JIT comptime execution against baked-in portable `mizu` VM comptime execution across:
- `bin/doir --corpus --build` on both the `full` and `core` conformance corpora (`--comptime-host=jit` vs `--comptime-host=mizu`, per-file status and diagnostics);
- `core/bin/doir-core` on the `core` conformance corpus (`--comptime-host=auto` vs `--comptime-host=mizu`);
- `tests/native/` ELF, Intel HEX, flat, and `O-Format` builds and `tests/mizu/` builds (exit codes, diagnostics, and byte-for-byte identical output artifacts).

Usage:
	uv run tests/hdet_diff.py
"""

import os
import pathlib
import platform
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tests"))
import conformance

EXE_SUFFIX = ".exe" if os.name == "nt" else ""
DOIR = ROOT / "bin" / ("doir" + EXE_SUFFIX)
DOIR_CORE = ROOT / "core" / "bin" / ("doir-core" + EXE_SUFFIX)
NATIVE_PROGRAMS = (
	"hello.doir",
	"calls.doir",
	"compute.doir",
	"compiles.doir",
	"freestanding_elf.doir",
	"freestanding_hex.doir",
	"freestanding_flat.doir",
	"reject_linux_flat.doir",
)


def has_native_x64():
	"""Whether this host supports the native System V `x64` DOIR-backend JIT comptime engine."""
	return platform.machine() in ("x86_64", "AMD64") and os.name != "nt"


def corpus_arguments(profile):
	"""Builds the `-g ... files -p programs` argument list for one conformance profile."""
	corpus = ROOT / "tests" / "conformance"
	cases = [
		case for case in sorted(corpus.glob("*.doir"))
		if conformance.profile_of(case, case.name.split(".")[0], case.name.split(".")[1]) == profile
	]
	support = [
		item for item in sorted(corpus.glob("support/*.doir"))
		if conformance.profile_of(item, "", "") == profile
	]
	parsed = {case: case.name.split(".") for case in cases}
	programs = [str(case) for case in cases if parsed[case][1].startswith("program")]
	files = [str(case) for case in cases if str(case) not in programs] + [str(item) for item in support]
	return ["-g", str(ROOT / "doir.peg")] + files + ["-p"] + programs


def compare_commands(label, jit_command, mizu_command, profile):
	"""Runs `jit_command` and `mizu_command` in parallel over `profile` and returns any per-file status or diagnostic mismatches."""
	arguments = corpus_arguments(profile)
	jit_proc = subprocess.Popen(jit_command + arguments, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
	mizu_proc = subprocess.Popen(mizu_command + arguments, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
	jit_stdout, jit_stderr = jit_proc.communicate(timeout=600)
	mizu_stdout, mizu_stderr = mizu_proc.communicate(timeout=600)
	jit_reports = conformance.results(jit_stdout)
	mizu_reports = conformance.results(mizu_stdout)
	problems = []
	if not jit_reports:
		problems.append(f"{label}: jit produced no results (exit {jit_proc.returncode}): {jit_stderr.strip()}")
	if not mizu_reports:
		problems.append(f"{label}: mizu produced no results (exit {mizu_proc.returncode}): {mizu_stderr.strip()}")
	if problems:
		return problems
	if jit_proc.returncode != mizu_proc.returncode:
		problems.append(f"{label}: exit codes differ (jit={jit_proc.returncode}, mizu={mizu_proc.returncode})")
	all_keys = sorted(set(jit_reports) | set(mizu_reports))
	for key in all_keys:
		jit_entry = jit_reports.get(key)
		mizu_entry = mizu_reports.get(key)
		if jit_entry != mizu_entry:
			jit_text = "\n    ".join(jit_entry[1]) if jit_entry else "<missing>"
			mizu_text = "\n    ".join(mizu_entry[1]) if mizu_entry else "<missing>"
			problems.append(f"{label}: {key} differs between jit and mizu\n  jit:\n    {jit_text}\n  mizu:\n    {mizu_text}")
	return problems


def collect_artifacts(directory):
	"""Reads every emitted file under `directory` as a map from relative path to raw bytes."""
	base = pathlib.Path(directory)
	artifacts = {}
	for path in sorted(base.rglob("*")):
		if path.is_file():
			artifacts[str(path.relative_to(base))] = path.read_bytes()
	return artifacts


def compare_build_program(source_path):
	"""Builds `source_path` with both `jit` and `mizu` in parallel and checks identical exit status, diagnostics, and artifact bytes."""
	with tempfile.TemporaryDirectory() as jit_dir, tempfile.TemporaryDirectory() as mizu_dir:
		jit_proc = subprocess.Popen([str(DOIR), "--comptime-host=jit", str(source_path)], cwd=jit_dir, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
		mizu_proc = subprocess.Popen([str(DOIR), "--comptime-host=mizu", str(source_path)], cwd=mizu_dir, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
		jit_stdout, jit_stderr = jit_proc.communicate(timeout=180)
		mizu_stdout, mizu_stderr = mizu_proc.communicate(timeout=180)
		problems = []
		name = str(source_path.relative_to(ROOT))
		if jit_proc.returncode != mizu_proc.returncode:
			problems.append(f"{name}: exit code differs (jit={jit_proc.returncode}, mizu={mizu_proc.returncode})")
		if jit_stdout != mizu_stdout or jit_stderr != mizu_stderr:
			problems.append(f"{name}: diagnostics differ between jit and mizu\n  jit stderr: {jit_stderr.strip()}\n  mizu stderr: {mizu_stderr.strip()}")
		jit_artifacts = collect_artifacts(jit_dir)
		mizu_artifacts = collect_artifacts(mizu_dir)
		if sorted(jit_artifacts) != sorted(mizu_artifacts):
			problems.append(f"{name}: emitted artifact sets differ (jit={sorted(jit_artifacts)}, mizu={sorted(mizu_artifacts)})")
		else:
			for artifact_name, jit_bytes in jit_artifacts.items():
				mizu_bytes = mizu_artifacts[artifact_name]
				if jit_bytes != mizu_bytes:
					problems.append(f"{name}: artifact `{artifact_name}` differs ({len(jit_bytes)} vs {len(mizu_bytes)} bytes)")
		return problems


def main():
	"""Runs the `H-Det` differential checks between `jit` and `mizu` and exits 1 on any disagreement."""
	if not DOIR.exists():
		print(f"hdet_diff: {DOIR} is missing; build it with `dub build --config=doir --compiler=ldc2`", file=sys.stderr)
		return 1
	if not DOIR_CORE.exists():
		print(f"hdet_diff: {DOIR_CORE} is missing; build it with `dub build --config=check --compiler=ldc2` in `core/`", file=sys.stderr)
		return 1
	if not has_native_x64():
		print("hdet_diff: skipped native x64 differential on non-x86-64 host")
		return 0

	all_problems = []
	corpus_checks = [
		("doir --corpus --build (full)", [str(DOIR), "--corpus", "--build", "--comptime-host=jit"], [str(DOIR), "--corpus", "--build", "--comptime-host=mizu"], "full"),
		("doir --corpus --build (core)", [str(DOIR), "--corpus", "--build", "--comptime-host=jit"], [str(DOIR), "--corpus", "--build", "--comptime-host=mizu"], "core"),
		("doir-core (core)", [str(DOIR_CORE), "--comptime-host=auto"], [str(DOIR_CORE), "--comptime-host=mizu"], "core"),
	]
	for label, jit_cmd, mizu_cmd, profile in corpus_checks:
		all_problems.extend(compare_commands(label, jit_cmd, mizu_cmd, profile))

	build_targets = [ROOT / "tests" / "native" / name for name in NATIVE_PROGRAMS]
	build_targets.extend(sorted((ROOT / "tests" / "mizu").glob("*.doir")))
	for source_path in build_targets:
		all_problems.extend(compare_build_program(source_path))

	for problem in all_problems:
		print(problem)
	if all_problems:
		print(f"hdet_diff: {len(all_problems)} disagreement(s) between jit and mizu", file=sys.stderr)
		return 1
	print(f"hdet_diff: all {len(corpus_checks)} corpus profiles and {len(build_targets)} program builds match bit-for-bit across jit and mizu")
	return 0


if __name__ == "__main__":
	sys.exit(main())
