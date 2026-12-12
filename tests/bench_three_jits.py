#!/usr/bin/env python3
"""Builds release `libdoir-release.a` and runs head-to-head benchmarks comparing **Mizu JIT**, **Core JIT**, and **Full JIT**.

Usage:
  tests/bench_three_jits.py [--no-build] [--json OUT.json]
"""
import argparse
import json
import os
import shutil
import statistics
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BIN_DIR = os.path.join(ROOT, "bin")
BENCH_C = os.path.join(ROOT, "tests", "bench_three_jits.c")
INCLUDE = os.path.join(ROOT, "include")
CORE_INCLUDE = os.path.join(ROOT, "core", "include")
TIERS = ("mizu", "core", "full")


def find_c_compiler():
	"""Returns an available C99 compiler."""
	for candidate in (os.environ.get("CC"), "cc", "clang", "gcc"):
		if candidate and shutil.which(candidate):
			return candidate
	sys.exit("bench_three_jits: no C compiler found")


def run_json(command):
	"""Runs `command` in `ROOT` and parses its final JSON output line."""
	completed = subprocess.run(command, cwd=ROOT, capture_output=True, text=True, check=True)
	lines = [line.strip() for line in completed.stdout.splitlines() if line.strip()]
	return json.loads(lines[-1])


def format_table(results):
	"""Formats a human-readable comparison table across Mizu JIT, Core JIT, and Full JIT."""
	rows = [
		("Cold startup (ms)", "cold_startup_ms", "{:.2f}"),
		("Warm startup (ms)", "warm_startup_ms", "{:.2f}"),
		("Load 64 fns (ms)", "load_64fn_ms", "{:.2f}"),
		("Compile 64 fns (ms)", "compile_64fn_ms", "{:.2f}"),
		("Compile / fn (us)", "compile_per_fn_us", "{:.1f}"),
		("Edit 1 fn + re-JIT (ms)", "edit_rejit_ms", "{:.2f}"),
		("Dispatch doir_call (ns)", "dispatch_call_ns", "{:.1f}"),
		("Dispatch doir_call_raw (ns)", "dispatch_call_raw_ns", "{:.1f}"),
		("Dispatch doir_address_of (ns)", "dispatch_address_of_ns", "{:.1f}"),
		("fib(26) (ms)", "fib26_ms", "{:.3f}"),
		("fib(30) (ms)", "fib30_ms", "{:.2f}"),
		("sum_to(5,000,000) (ms)", "sum_5m_ms", "{:.2f}"),
		("collatz_sum(50,000) (ms)", "collatz_50k_ms", "{:.2f}"),
	]
	header = f"{'Metric':<30} | {'Mizu JIT':>12} | {'Core JIT':>12} | {'Full JIT':>12} | {'Core vs Mizu':>13}"
	sep = "-" * len(header)
	out = [header, sep]
	for label, key, fmt in rows:
		mizu_val = results["mizu"][key]
		core_val = results["core"][key]
		full_val = results["full"][key]
		ratio = (mizu_val / core_val) if core_val > 0 else 0.0
		ratio_text = f"{ratio:.2f}x" if ratio >= 1.0 else f"{1.0 / ratio:.2f}x slower"
		out.append(
			f"{label:<30} | {fmt.format(mizu_val):>12} | {fmt.format(core_val):>12} | {fmt.format(full_val):>12} | {ratio_text:>13}"
		)
	return "\n".join(out)


def main():
	"""Builds release `libdoir` and benchmarks all three JIT tiers."""
	parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
	parser.add_argument("--no-build", action="store_true", help="skip rebuilding libdoir-release.a")
	parser.add_argument("--json", metavar="PATH", help="write JSON benchmark results to PATH")
	parsed = parser.parse_args()

	if not parsed.no_build:
		subprocess.run(
			[sys.executable, os.path.join(ROOT, "tools", "build_capi.py"), "--static", "--release"],
			cwd=ROOT,
			check=True,
		)

	cc = find_c_compiler()
	lib_path = os.path.join(BIN_DIR, "libdoir-release.a")
	bench_exe = os.path.join(BIN_DIR, "bench_three_jits")
	sys_libs = ["-lffi", "-lpthread", "-lm"]
	if sys.platform.startswith("linux"):
		sys_libs.append("-ldl")
	subprocess.run(
		[
			cc,
			"-std=c99",
			"-Wall",
			"-Wextra",
			"-Werror",
			"-pedantic",
			"-O3",
			f"-I{INCLUDE}",
			f"-I{CORE_INCLUDE}",
			BENCH_C,
			lib_path,
			*sys_libs,
			"-o",
			bench_exe,
		],
		cwd=ROOT,
		check=True,
	)

	results = {}
	for tier in TIERS:
		cold_runs = [
			run_json([bench_exe, "--mode=cold", f"--tier={tier}", "--prelude-dir=."])["cold_startup_ms"]
			for _ in range(3)
		]
		with tempfile.TemporaryDirectory(prefix=f"doir-bench-{tier}-") as cache_dir:
			suite = run_json([
				bench_exe,
				"--mode=suite",
				f"--tier={tier}",
				"--prelude-dir=.",
				f"--module-root={cache_dir}",
			])
		suite["cold_startup_ms"] = round(statistics.median(cold_runs), 3)
		suite["cold_runs_ms"] = cold_runs
		results[tier] = suite

	print("\n" + format_table(results) + "\n", flush=True)
	if parsed.json:
		with open(parsed.json, "w", encoding="utf-8") as handle:
			json.dump(results, handle, indent=2)
			handle.write("\n")


if __name__ == "__main__":
	main()
