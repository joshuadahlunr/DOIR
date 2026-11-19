#!/usr/bin/env python3
"""Checks the machine primitives' comptime bodies (`doir.core.primitives`, rule C-Interpret) against the spec's rules on seeded operands at every width (`roadmap.md` Phase 5).

Integers are checked against exact arithmetic: wrapping at the width (N-Wrap), undefined division by zero and shifts by the width or more (N-Undefined), extension and truncation (N-Convert) and overflow tests (N-Overflow).
binary32 and binary64 floats are checked against `../tests/software_float.py`'s IEEE 754 reference (N-Float), NaN payloads aside, and conversions through floats against the host's (N-FloatConvert).
It builds `bin/doir-core-primitives` first unless `--no-build` is given.

    python3 tests/primitives.py [cases] [--no-build]
"""

import argparse
import math
import pathlib
import random
import struct
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT.parent / "tests"))
import software_float  # noqa: E402

DEFINED, UNDEFINED, UNSUPPORTED = 0, 1, 2
INTEGER_BINARY = ["add", "subtract", "multiply", "divide", "remainder", "max", "min", "isEqual", "isNotEqual", "isLess", "isLessEqual", "isGreater", "isGreaterEqual",
	"bitwiseAnd", "bitwiseOr", "bitwiseXor", "shiftLeft", "shiftRight"]
INTEGER_UNARY = ["negate", "isNegative", "isPositive", "bitwiseNot"]
OVERFLOW = ["add", "subtract", "multiply", "negate"]


def signed_of(bits, width):
	"""`bits` of a `width`-bit integer read as two's complement."""
	return bits - (1 << width) if bits >> (width - 1) & 1 else bits


def value_of(bits, width, signed):
	"""What a `width`-bit operand stands for."""
	return signed_of(bits, width) if signed else bits


def integer_expected(name, width, signed, a, b):
	"""The spec's answer for an integer primitive, as (status, bits)."""
	mask = (1 << width) - 1
	x, y = value_of(a, width, signed), value_of(b, width, signed)
	wrap = lambda v: (DEFINED, v & mask)
	if name in ("divide", "remainder"):
		if y == 0:
			return UNDEFINED, 0
		quotient = abs(x) // abs(y) * (1 if (x < 0) == (y < 0) else -1)
		return wrap(quotient if name == "divide" else x - quotient * y)
	if name in ("shiftLeft", "shiftRight"):
		if b >= width:
			return UNDEFINED, 0
		return wrap(x << b if name == "shiftLeft" else x >> b)
	results = {
		"add": x + y, "subtract": x - y, "multiply": x * y, "max": max(x, y), "min": min(x, y),
		"isEqual": int(x == y), "isNotEqual": int(x != y), "isLess": int(x < y), "isLessEqual": int(x <= y), "isGreater": int(x > y), "isGreaterEqual": int(x >= y),
		"bitwiseAnd": a & b, "bitwiseOr": a | b, "bitwiseXor": a ^ b,
		"negate": -x, "isNegative": int(x < 0), "isPositive": int(x > 0), "bitwiseNot": ~a,
	}
	return wrap(results[name])


def overflow_expected(name, width, signed, a, b):
	"""Whether the exact result leaves the type's range (N-Overflow)."""
	x, y = value_of(a, width, signed), value_of(b, width, signed)
	exact = {"add": x + y, "subtract": x - y, "multiply": x * y, "negate": -x}[name]
	low, high = (-(1 << (width - 1)), (1 << (width - 1)) - 1) if signed else (0, (1 << width) - 1)
	return DEFINED, int(not low <= exact <= high)


FLOAT_NAMES = {"add": "add", "multiply": "multiply", "divide": "divide", "remainder": "remainder"}


def float_expected(name, f, a, b):
	"""The IEEE 754 answer for a float primitive, from software_float's reference, as (status, bits)."""
	if name in FLOAT_NAMES:
		return DEFINED, software_float.reference_binary(f, FLOAT_NAMES[name], a, b)
	if name == "subtract":
		return DEFINED, software_float.reference_binary(f, "add", a, b ^ f.sign)
	x, y = software_float.to_host(f, a), software_float.to_host(f, b)
	comparisons = {"isEqual": x == y, "isNotEqual": x != y, "isLess": x < y, "isLessEqual": x <= y, "isGreater": x > y, "isGreaterEqual": x >= y}
	return DEFINED, int(comparisons[name])


def same_float(f, got, want):
	"""Equal bits, or both NaN, whose payloads may differ."""
	return got == want or (software_float.is_nan_bits(f, got) and software_float.is_nan_bits(f, want))


def cases(count, rng):
	"""Yields (line, expected, float format or None) for each case."""
	for _ in range(count):
		width = rng.randint(1, 64)
		signed = rng.random() < 0.5
		a, b = rng.getrandbits(width), rng.getrandbits(width)
		if rng.random() < 0.2:
			b = rng.randrange(width + 2) & ((1 << width) - 1)
		name = rng.choice(INTEGER_BINARY + INTEGER_UNARY)
		yield f"{name} {width} {int(signed)} 0 {a:x} {b:x}", integer_expected(name, width, signed, a, b), None
		name = rng.choice(OVERFLOW)
		yield f"overflow:{name} {width} {int(signed)} 0 {a:x} {b:x}", overflow_expected(name, width, signed, a, b), None
		out = rng.randint(1, 64)
		target = (out, rng.random() < 0.5)
		widened = (signed_of(a, width) if signed else a) & ((1 << out) - 1)
		yield f"convert:{out}:{int(target[1])}:0 {width} {int(signed)} 0 {a:x} 0", (DEFINED, widened), None
	for f in (software_float.Format(32, 8), software_float.Format(64, 11)):
		for _ in range(count):
			a, b = software_float.interesting(f, rng), software_float.interesting(f, rng)
			name = rng.choice(list(FLOAT_NAMES) + ["subtract", "isEqual", "isNotEqual", "isLess", "isLessEqual", "isGreater", "isGreaterEqual"])
			yield f"{name} {f.width} 0 1 {a:x} {b:x}", float_expected(name, f, a, b), f


def main():
	"""Runs the seeded cases through the runner and reports the first disagreement; returns 1 on one."""
	parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
	parser.add_argument("cases", nargs="?", type=int, default=4000, help="cases per kind")
	parser.add_argument("--no-build", action="store_true", help="use bin/doir-core-primitives as it is")
	args = parser.parse_args()
	if not args.no_build:
		subprocess.run(["dub", "build", "--config=primitives", "--compiler=ldc2", "-q"], cwd=ROOT, check=True)
	rng = random.Random(0xC1)
	generated = list(cases(args.cases, rng))
	with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False) as file:
		file.write("".join(line + "\n" for line, _, _ in generated))
		path = file.name
	run = subprocess.run([str(ROOT / "bin" / "doir-core-primitives"), path], capture_output=True, text=True)
	pathlib.Path(path).unlink()
	if run.returncode != 0:
		print(f"primitives: the runner exited {run.returncode}; check that every case line names a primitive\n{run.stderr}", file=sys.stderr)
		return 1
	answers = run.stdout.splitlines()
	if len(answers) != len(generated):
		print(f"primitives: {len(answers)} answers for {len(generated)} cases; the runner stopped early", file=sys.stderr)
		return 1
	for (line, (status, bits), f), answer in zip(generated, answers):
		got_status, got_bits = answer.split()
		got_status, got_bits = int(got_status), int(got_bits, 16)
		agrees = got_status == status and (status != DEFINED or (same_float(f, got_bits, bits) if f else got_bits == bits))
		if not agrees:
			print(f"primitives: {line} gives status {got_status} bits {got_bits:#x}, and the spec {status} {bits:#x}; fix doir.core.primitives (C-Interpret)", file=sys.stderr)
			return 1
	print(f"primitives: all {len(generated)} cases agree")
	return 0


if __name__ == "__main__":
	sys.exit(main())
