#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["pe>=0.6"]
# ///
"""Verifies DOIR+ (`doir_plus.peg` + `tools/doirp.py`) grammar checks, error diagnostics, native x86-64 compilation, and `.doirp` DWARF/gdb source debugging."""

import os
import pathlib
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "tests"))

import doir_grammar  # noqa: E402
import doirp  # noqa: E402
import native_run  # noqa: E402


def check_syntax_fixtures():
	"""Preprocesses every `.doirp` fixture and validates the output against `doir.peg`."""
	parser = doir_grammar.load(doir_grammar.GRAMMAR)
	fixtures = [
		ROOT / "tests" / "test_sample.doirp",
		ROOT / "tests" / "test_comprehensive.doirp",
		ROOT / "tests" / "native" / "doirp_features.doirp",
	]
	problems = []
	for path in fixtures:
		try:
			lowered = doirp.preprocess(path.read_text(encoding="utf-8"), filename=str(path))
			doir_grammar.parse(parser, lowered)
		except Exception as exc:
			problems.append(f"{path.name}: {exc}")
	return problems


def check_negative_diagnostics():
	"""Verifies invalid DOIR+ constructs produce clear `LoweringError` diagnostics."""
	cases = [
		("bare inferred constant", "x := 1\n", "V-Literal"),
		("tail followed by call", "f := () -> std.u64 => {\n\ttail g()()\n}\n", "`tail` call"),
		("modifier without call", "f := (x: std.u64) -> std.u64 => tail x\n", "requires a call"),
	]
	problems = []
	for label, source, needle in cases:
		try:
			doirp.preprocess(source, filename="neg.doirp")
			problems.append(f"negative/{label}: expected LoweringError containing `{needle}`")
		except doirp.LoweringError as exc:
			if needle not in str(exc):
				problems.append(f"negative/{label}: expected `{needle}`, got `{exc}`")
	return problems


def check_native_doirp():
	"""Lowers `tests/native/doirp_features.doirp`, builds with `bin/doir` + DWARF v4, runs natively, and verifies `gdb` breaks on `.doirp` lines."""
	source = ROOT / "tests" / "native" / "doirp_features.doirp"
	src_text = source.read_text(encoding="utf-8")
	src_lines = src_text.splitlines()
	bp_entry_line = next(i + 1 for i, line in enumerate(src_lines) if "px : i64 = std.pointers.load_field" in line)
	bp_line = next(i + 1 for i, line in enumerate(src_lines) if "result := sum_xy" in line)
	lowered = doirp.preprocess(src_text, filename=str(source))
	with tempfile.TemporaryDirectory() as out_dir:
		lowered_path = ROOT / "tests" / "native" / f".doirp_features_{os.getpid()}.doir"
		try:
			lowered_path.write_text(lowered, encoding="utf-8")
			built = native_run.build_program(lowered_path, out_dir)
		finally:
			if lowered_path.exists():
				lowered_path.unlink()
		if built.returncode != 0:
			return [f"doirp_features.doirp: build failed (exit {built.returncode}): {built.stderr.strip()}"]
		binary = pathlib.Path(out_dir) / "program"
		if not binary.exists():
			return ["doirp_features.doirp: missing `program` artifact"]
		problems = native_run.check_readelf(binary, expect_dynamic=True, required_symbols=("write", "exit"))
		if problems:
			return problems
		dwarfdump = shutil.which("llvm-dwarfdump")
		if dwarfdump is not None:
			verified = subprocess.run([dwarfdump, "--verify", str(binary)], capture_output=True, text=True, timeout=30)
			if verified.returncode != 0 or "No errors." not in verified.stdout:
				return [f"doirp_features.doirp: `llvm-dwarfdump --verify` failed: {verified.stdout.strip()} {verified.stderr.strip()}"]
		if native_run.can_execute_linux_x64():
			os.chmod(binary, 0o755)
			ran = subprocess.run([str(binary)], capture_output=True, text=True, timeout=30)
			if ran.stdout != "doirp ok\n" or ran.returncode != 0:
				return [f"doirp_features.doirp: native run failed (exit {ran.returncode}, stdout={ran.stdout!r})"]
			gdb = shutil.which("gdb")
			if gdb is not None:
				gdb_cmd = [
					gdb, "-nx", "-batch",
					"-ex", f"break doirp_features.doirp:{bp_entry_line}",
					"-ex", f"break doirp_features.doirp:{bp_line}",
					"-ex", "run",
					"-ex", "bt",
					"-ex", "print factor",
					"-ex", "print pt->x",
					"-ex", "print pt->y",
					"-ex", "continue",
					"-ex", "print sum_xy",
					"-ex", "continue",
					str(binary),
				]
				dbg = subprocess.run(gdb_cmd, capture_output=True, text=True, timeout=30)
				if dbg.returncode != 0:
					return [f"doirp_features.doirp: `gdb -batch` failed: {dbg.stderr.strip()}\n{dbg.stdout}"]
				for expected in (
					"scale_and_sum",
					f"doirp_features.doirp:{bp_entry_line}",
					f"doirp_features.doirp:{bp_line}",
					"$1 = 4",
					"$2 = 3",
					"$3 = 5",
					"$4 = 32",
				):
					if expected not in dbg.stdout:
						return [f"doirp_features.doirp: `gdb -batch` output missing `{expected}`:\n{dbg.stdout}"]
		return []


def main():
	if not native_run.DOIR.exists():
		print(f"doirp_run: {native_run.DOIR} is missing; build it with `dub build --config=doir --compiler=ldc2`", file=sys.stderr)
		return 1
	checks = [
		("syntax fixtures", check_syntax_fixtures),
		("negative diagnostics", check_negative_diagnostics),
		("doirp_features.doirp native + DWARF/gdb", check_native_doirp),
	]
	failed = 0
	for label, fn in checks:
		problems = fn()
		if problems:
			failed += 1
			for problem in problems:
				print(problem)
	print(f"doirp_run: {len(checks) - failed}/{len(checks)} DOIR+ checks passed")
	return 1 if failed else 0


if __name__ == "__main__":
	sys.exit(main())
