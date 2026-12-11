#!/usr/bin/env python3
"""Checks native `x64` JIT and portable `mizu` VM IEEE 754 float execution against `../tests/software_float.py`'s emulated software-float model (`roadmap.md` Phase 10, `N-Float`, `N-FloatConvert`).

Generates seeded edge-biased binary32 and binary64 operands for `add`, `subtract`, `multiply`, `divide`, `remainder`, `square_root`, `is_equal`, `is_less`, float-to-float, integer-to-float, and float-to-integer conversions, runs them through compiled DOIR functions via `bin/doir-core-std-suite --float-parity`, and verifies bit-for-bit equality (NaN payloads aside) across native `x64`, `mizu`, and the emulated model.

Usage:
	python3 tests/float_parity.py [cases] [--no-build]
"""

import argparse
import math
import os
import pathlib
import random
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT.parent / "tests"))
import software_float

EXE_SUFFIX = ".exe" if os.name == "nt" else ""
SUITE = ROOT / "bin" / ("doir-core-std-suite" + EXE_SUFFIX)


def generate_cases(count, random_generator):
	"""Yields `(line, expected_bits, out_format_or_none)` tuples covering binary32 and binary64 arithmetic, comparisons, and conversions."""
	f32 = software_float.Format(32, 8)
	f64 = software_float.Format(64, 11)
	formats = [("f32", f32), ("f64", f64)]

	for prefix, float_format in formats:
		binary_ops = [
			("add", lambda left_bits, right_bits, spec=float_format: software_float.add_bits(spec, left_bits, right_bits)),
			("sub", lambda left_bits, right_bits, spec=float_format: software_float.add_bits(spec, left_bits, right_bits ^ spec.sign)),
			("mul", lambda left_bits, right_bits, spec=float_format: software_float.multiply_bits(spec, left_bits, right_bits)),
			("div", lambda left_bits, right_bits, spec=float_format: software_float.divide_bits(spec, left_bits, right_bits)),
			("rem", lambda left_bits, right_bits, spec=float_format: software_float.remainder_bits(spec, left_bits, right_bits)),
		]
		for op_name, model in binary_ops:
			for _ in range(count):
				left = software_float.interesting(float_format, random_generator)
				right = software_float.interesting(float_format, random_generator)
				yield f"{prefix}_{op_name} {left:x} {right:x}", model(left, right), float_format

		for _ in range(count):
			operand = software_float.interesting(float_format, random_generator) & ~float_format.sign if random_generator.randrange(4) else software_float.interesting(float_format, random_generator)
			yield f"{prefix}_sqrt {operand:x} 0", software_float.square_root_bits(float_format, operand), float_format

		for _ in range(count):
			left = software_float.interesting(float_format, random_generator)
			right = software_float.interesting(float_format, random_generator)
			yield f"{prefix}_eq {left:x} {right:x}", software_float.is_equal_bits(float_format, left, right), None
			yield f"{prefix}_lt {left:x} {right:x}", software_float.is_less_bits(float_format, left, right), None

	for _ in range(count):
		val32 = software_float.interesting(f32, random_generator)
		yield f"f32_to_f64 {val32:x} 0", software_float.float_to_float_bits(f32, f64, val32), f64
		val64 = software_float.interesting(f64, random_generator)
		yield f"f64_to_f32 {val64:x} 0", software_float.float_to_float_bits(f64, f32, val64), f32

	int_count = max(count // 4, 64)
	for prefix, out_format in formats:
		for width in (8, 16, 32, 64):
			for signed in (False, True):
				int_prefix = ("i" if signed else "u") + str(width)
				for _ in range(int_count):
					raw = random_generator.randrange(1 << width) >> random_generator.randrange(width)
					yield f"{int_prefix}_to_{prefix} {raw:x} 0", software_float.integer_to_float_bits(width, signed, out_format, raw), out_format

	for prefix, src_format in formats:
		for width in (8, 16, 32, 64):
			for signed in (False, True):
				int_prefix = ("i" if signed else "u") + str(width)
				low, high = (-(1 << (width - 1)), (1 << (width - 1)) - 1) if signed else (0, (1 << width) - 1)
				emitted = 0
				while emitted < int_count:
					operand = software_float.interesting(src_format, random_generator)
					if software_float.is_nan_bits(src_format, operand) or (operand & ~src_format.sign & src_format.mask) == src_format.exponent_mask:
						continue
					truncated = math.trunc(software_float.exact(src_format, operand))
					if not low <= truncated <= high:
						continue
					emitted += 1
					yield f"{prefix}_to_{int_prefix} {operand:x} 0", software_float.float_to_integer_bits(src_format, width, signed, operand), None


def matches(out_format, got, want):
	"""Whether `got` matches `want`: bit-for-bit, except any NaN matches any NaN for float outputs."""
	if out_format is not None:
		return software_float.same(out_format, got, want)
	return got == want


def main():
	"""Builds `bin/doir-core-std-suite` unless `--no-build`, runs seeded float parity cases, and exits 1 on any disagreement."""
	parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
	parser.add_argument("cases", nargs="?", type=int, default=400, help="cases per float operation")
	parser.add_argument("--no-build", action="store_true", help="use bin/doir-core-std-suite as it is")
	options = parser.parse_args()
	if not options.no_build:
		subprocess.run(["dub", "build", "--config=std-suite", "--compiler=ldc2", "-q"], cwd=ROOT, check=True)
	if not SUITE.exists():
		print(f"float_parity: {SUITE} is missing; build it with `dub build --config=std-suite --compiler=ldc2`", file=sys.stderr)
		return 1

	random_generator = random.Random(7540)
	generated = list(generate_cases(options.cases, random_generator))
	with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False) as handle:
		handle.write("".join(line + "\n" for line, _, _ in generated))
		cases_path = handle.name
	try:
		ran = subprocess.run([str(SUITE), "--float-parity", cases_path], capture_output=True, text=True, timeout=120)
	finally:
		pathlib.Path(cases_path).unlink(missing_ok=True)
	if ran.returncode != 0:
		print(f"float_parity: runner exited {ran.returncode}\n{ran.stderr}", file=sys.stderr)
		return 1
	answers = ran.stdout.splitlines()
	if len(answers) != len(generated):
		print(f"float_parity: got {len(answers)} answers for {len(generated)} cases", file=sys.stderr)
		return 1
	for (line, want, out_fmt), answer in zip(generated, answers):
		parts = answer.split()
		if len(parts) != 2:
			print(f"float_parity: malformed output line `{answer}` for `{line}`", file=sys.stderr)
			return 1
		x64_bits, mizu_bits = int(parts[0], 16), int(parts[1], 16)
		if not matches(out_fmt, x64_bits, want):
			print(f"float_parity: x64 `{line}` gave {x64_bits:#x}, emulated model gave {want:#x}", file=sys.stderr)
			return 1
		if not matches(out_fmt, mizu_bits, want):
			print(f"float_parity: mizu `{line}` gave {mizu_bits:#x}, emulated model gave {want:#x}", file=sys.stderr)
			return 1
		if not matches(out_fmt, x64_bits, mizu_bits):
			print(f"float_parity: x64 vs mizu mismatch on `{line}` ({x64_bits:#x} vs {mizu_bits:#x})", file=sys.stderr)
			return 1
	print(f"float_parity: all {len(generated)} native x64 and mizu float cases match software_float bit-for-bit")
	return 0


if __name__ == "__main__":
	sys.exit(main())
