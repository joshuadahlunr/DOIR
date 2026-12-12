#!/usr/bin/env python3
"""Enforces DOIRcore CI JIT performance budgets against `tests/jit_budget.json` (`roadmap.md` Phase 13).

Builds release `libdoir_core-release.a`, compiles `tests/jit_budget.c`, measures Mizu JIT and Core JIT cold/warm startup, 64-function compile time, `doir_address_of` dispatch latency, and hot execution (`fib(26)`, `sum_to(2M)`), and verifies every metric stays within its published CI ceiling.

Usage:
  tests/jit_budget.py [--no-build] [--update-baseline]
"""
import argparse
import json
import os
import shutil
import statistics
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BIN_DIR = os.path.join(ROOT, "bin")
BUDGET_C = os.path.join(ROOT, "tests", "jit_budget.c")
BUDGET_JSON = os.path.join(ROOT, "tests", "jit_budget.json")
INCLUDE = os.path.join(ROOT, "include")

METRICS = [
	("cold_startup_ms", "Cold startup (ms)", 4.0, 25.0),
	("warm_startup_ms", "Warm startup (ms)", 4.0, 5.0),
	("compile_64fn_ms", "Compile 64 fns (ms)", 4.0, 10.0),
	("compile_per_fn_us", "Compile / fn (us)", 4.0, 200.0),
	("dispatch_address_of_ns", "address_of dispatch (ns)", 4.0, 100.0),
	("fib26_ms", "fib(26) (ms)", 4.0, 5.0),
	("sum_2m_ms", "sum_to(2M) (ms)", 4.0, 5.0),
]


def find_c_compiler():
	"""Returns an available C99 compiler."""
	for candidate in (os.environ.get("CC"), "cc", "clang", "gcc"):
		if candidate and shutil.which(candidate):
			return candidate
	sys.exit("jit_budget: no C compiler found")


def run_json(command):
	"""Runs `command` and parses the final JSON line from stdout."""
	completed = subprocess.run(command, cwd=ROOT, capture_output=True, text=True, check=True)
	lines = [line.strip() for line in completed.stdout.splitlines() if line.strip()]
	return json.loads(lines[-1])


def measure(exe):
	"""Measures Mizu JIT (and Core JIT when supported) and returns a dict keyed by tier."""
	tiers = ["mizu"]
	if run_json([exe, "--mode=supported"])["core_supported"]:
		tiers.append("core")
	measured = {}
	for tier in tiers:
		cold_samples = [
			run_json([exe, "--mode=cold", f"--tier={tier}", "--prelude-dir=.."])["cold_startup_ms"]
			for _ in range(3)
		]
		suite = run_json([exe, "--mode=suite", f"--tier={tier}", "--prelude-dir=.."])
		suite["cold_startup_ms"] = round(statistics.median(cold_samples), 3)
		measured[tier] = suite
	return measured


def main():
	"""Builds and runs DOIRcore JIT budget checks."""
	parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
	parser.add_argument("--no-build", action="store_true", help="skip rebuilding libdoir_core-release.a")
	parser.add_argument("--update-baseline", action="store_true", help="write measured baselines and budgets to tests/jit_budget.json")
	parsed = parser.parse_args()

	if not parsed.no_build:
		subprocess.run(
			[sys.executable, os.path.join(ROOT, "tools", "build_capi.py"), "--static", "--release"],
			cwd=ROOT,
			check=True,
		)

	cc = find_c_compiler()
	lib_path = os.path.join(BIN_DIR, "libdoir_core-release.a")
	exe_path = os.path.join(BIN_DIR, "jit_budget")
	sys_libs = ["-lffi", "-lpthread", "-lm"]
	if sys.platform.startswith("linux"):
		sys_libs.append("-ldl")
	subprocess.run(
		[cc, "-std=c99", "-Wall", "-Wextra", "-Werror", "-pedantic", "-O3", f"-I{INCLUDE}", BUDGET_C, lib_path, *sys_libs, "-o", exe_path],
		cwd=ROOT,
		check=True,
	)

	measured = measure(exe_path)
	if parsed.update_baseline:
		payload = {"schema_version": 1, "headroom_note": "CI budget = max(baseline * 4.0, baseline + floor) to tolerate runner jitter while catching regressions", "tiers": {}}
		for tier, values in measured.items():
			tier_entry = {}
			for key, _, mult, floor in METRICS:
				base = values[key]
				tier_entry[key] = {
					"baseline": base,
					"budget_max": round(max(base * mult, base + floor), 2),
				}
			payload["tiers"][tier] = tier_entry
		with open(BUDGET_JSON, "w", encoding="utf-8") as handle:
			json.dump(payload, handle, indent="\t")
			handle.write("\n")
		print(f"Updated {BUDGET_JSON}")

	with open(BUDGET_JSON, encoding="utf-8") as handle:
		spec = json.load(handle)

	failed = False
	for tier, values in measured.items():
		if tier not in spec["tiers"]:
			continue
		print(f"\nDOIRcore JIT budget [{tier}]:")
		print(f"  {'Metric':<26} | {'Measured':>10} | {'Baseline':>10} | {'Budget':>10} | Status")
		print("  " + "-" * 72)
		for key, label, _, _ in METRICS:
			actual = values[key]
			entry = spec["tiers"][tier][key]
			ok = actual <= entry["budget_max"]
			if not ok:
				failed = True
			status = "ok" if ok else "EXCEEDED"
			print(f"  {label:<26} | {actual:>10.2f} | {entry['baseline']:>10.2f} | {entry['budget_max']:>10.2f} | {status}")
	if failed:
		sys.exit("jit_budget: one or more metrics exceeded CI budget")


if __name__ == "__main__":
	main()
