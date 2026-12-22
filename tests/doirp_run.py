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
	"""Compiles `tests/native/doirp_features.doirp` directly via `bin/doir` (`frontends/doirp.doir`, no Python preprocessor) + DWARF v4, runs natively, verifies `gdb` breaks on `.doirp` lines, and verifies `H-Det` parity between `jit` and `mizu` comptime hosts."""
	source = ROOT / "tests" / "native" / "doirp_features.doirp"
	src_lines = source.read_text(encoding="utf-8").splitlines()
	bp_entry_line = next(i + 1 for i, line in enumerate(src_lines) if "px : i64 = std.pointers.load_field" in line)
	bp_line = next(i + 1 for i, line in enumerate(src_lines) if "result := sum_xy" in line)
	with tempfile.TemporaryDirectory() as out_dir, tempfile.TemporaryDirectory() as mizu_dir:
		built = subprocess.run([str(native_run.DOIR), "--comptime-host=jit", str(source)], cwd=out_dir, capture_output=True, text=True, timeout=120)
		if built.returncode != 0:
			return [f"doirp_features.doirp: direct build failed (exit {built.returncode}): {built.stderr.strip()}"]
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
		mizu_built = subprocess.run([str(native_run.DOIR), "--comptime-host=mizu", str(source)], cwd=mizu_dir, capture_output=True, text=True, timeout=60)
		mizu_binary = pathlib.Path(mizu_dir) / "program"
		if mizu_built.returncode != 0 or not mizu_binary.exists():
			return [f"doirp_features.doirp: `--comptime-host=mizu` build failed (exit {mizu_built.returncode}): {mizu_built.stderr.strip()}"]
		if binary.read_bytes() != mizu_binary.read_bytes():
			return ["doirp_features.doirp: `--comptime-host=jit` and `--comptime-host=mizu` outputs differ (H-Det)"]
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


def check_embedded_doirp_and_raw_frontend():
	"""Verifies embedded `language "doirp" { ... }` (including `D-Assert`) and raw-byte `compiler.levels.bind_frontend` native builds."""
	embedded_src = """i64 : alias = std.i64
u8 : alias = std.u8
language "doirp" {
	add_plus := (a: i64, b: i64) -> i64 => a `std.integer.add` b
	deref := (T: deduced type, ptr: std.types.pointer(T)) -> T => {
		res : T = std.pointers.load(ptr)
		res
	}
}
c19 : i64 = 19
c23 : i64 = 23
i64_ptr : type = std.types.pointer(i64)
cell : i64_ptr = std.stack.allocate(i64)
r19 : i64 = std.comptime_to_runtime(c19)
_ : i64 = std.pointers.store(cell, r19)
loaded : i64 = deref(cell)
r23 : i64 = std.comptime_to_runtime(c23)
ans : i64 = add_plus(loaded, r23)
code : u8 = std.numbers.truncate(ans)
_ : _ = std.os.process.exit(code)
"""
	raw_src = """raw_fe : namespace = {
	emit_const : (src: compiler.byte_pointer, len: compiler.pointer_sized, blk: compiler.entity, before: compiler.entity) -> compiler.pointer_sized = {
		nm : compiler.byte_pointer = "raw_answer"
		ty : compiler.byte_pointer = "std.u8"
		lit : compiler.byte_pointer = "42"
		_ : compiler.entity = compiler.builder.create_lookup_literal(blk, before, nm, ty, lit)
		z : compiler.pointer_sized = 0
		_ : _ = std.return(z)
	}
	lang_name : compiler.byte_pointer = "raw_const"
	_ : _ = compiler.levels.bind_frontend(emit_const, lang_name)
}
language "raw_const" { ignored raw payload }
rt : std.u8 = std.comptime_to_runtime(raw_answer)
_ : _ = std.os.process.exit(rt)
"""
	for label, source_text in (("embedded language \"doirp\"", embedded_src), ("raw-byte bind_frontend", raw_src)):
		with tempfile.TemporaryDirectory() as tmp:
			src_path = pathlib.Path(tmp) / "test.doir"
			src_path.write_text(source_text, encoding="utf-8")
			built = subprocess.run([str(native_run.DOIR), str(src_path)], cwd=tmp, capture_output=True, text=True, timeout=60)
			binary = pathlib.Path(tmp) / "program"
			if built.returncode != 0 or not binary.exists():
				return [f"{label}: build failed (exit {built.returncode}): {built.stderr.strip()}"]
			if native_run.can_execute_linux_x64():
				os.chmod(binary, 0o755)
				ran = subprocess.run([str(binary)], capture_output=True, text=True, timeout=30)
				if ran.returncode != 42:
					return [f"{label}: expected exit code 42, got {ran.returncode}"]
	return []


def main():
	if not native_run.DOIR.exists():
		print(f"doirp_run: {native_run.DOIR} is missing; build it with `dub build --config=doir --compiler=ldc2`", file=sys.stderr)
		return 1
	checks = [
		("syntax fixtures", check_syntax_fixtures),
		("negative diagnostics", check_negative_diagnostics),
		("doirp_features.doirp direct native + DWARF/gdb + H-Det", check_native_doirp),
		("embedded language \"doirp\" + raw-byte bind_frontend", check_embedded_doirp_and_raw_frontend),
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
