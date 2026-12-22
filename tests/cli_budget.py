#!/usr/bin/env python3
"""Enforces full-DOIR CLI compile-latency and binary-size budgets against `tests/cli_budget.json`.

Builds release `bin/doir` (unless `--no-build` is passed), measures warm default-cache builds, warm `doir check`, cold `--no-cache` builds, and release `.text` size, verifies `H-Det` output parity (`auto == mizu`), and fails if any metric exceeds its published CI ceiling.

Usage:
  tests/cli_budget.py [--no-build] [--update-baseline]
"""

import argparse
import json
import os
import pathlib
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
EXE_SUFFIX = ".exe" if os.name == "nt" else ""
DOIR = ROOT / "bin" / ("doir" + EXE_SUFFIX)
BUDGET_JSON = ROOT / "tests" / "cli_budget.json"

METRICS = [
	("hello_warm_ms", "hello.doir warm (ms)", 2.0, 40.0),
	("hello_check_warm_ms", "check hello.doir warm (ms)", 2.0, 30.0),
	("hello_cold_ms", "hello.doir cold (ms)", 2.0, 150.0),
	("simd_warm_ms", "simd.doir warm (ms)", 2.0, 60.0),
	("calls_warm_ms", "calls.doir warm (ms)", 2.0, 20.0),
	("binary_text_kb", "bin/doir .text (KiB)", 1.15, 256.0),
]


def measure_command(args, cwd, env, runs, warmup):
	"""Runs `DOIR` with `args`, returning the median wall-clock time in milliseconds."""
	for _ in range(warmup):
		subprocess.run([str(DOIR), *args], cwd=cwd, env=env, check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
	samples = []
	for _ in range(runs):
		start = time.perf_counter()
		subprocess.run([str(DOIR), *args], cwd=cwd, env=env, check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
		samples.append((time.perf_counter() - start) * 1000.0)
	return round(statistics.median(samples), 2)


def measure_text_kb(binary_path):
	"""Returns the release binary's `.text` section size in KiB (falling back to on-disk size if `size` is unavailable)."""
	size_tool = shutil.which("size")
	if size_tool is not None:
		completed = subprocess.run([size_tool, str(binary_path)], capture_output=True, text=True, check=True)
		lines = [line.strip() for line in completed.stdout.splitlines() if line.strip()]
		if len(lines) >= 2:
			columns = lines[1].split()
			if columns and columns[0].isdigit():
				return round(int(columns[0]) / 1024.0, 2)
	return round(binary_path.stat().st_size / 1024.0, 2)


def measure():
	"""Measures all CLI latency and size metrics and verifies `H-Det` parity between `auto` and `mizu`."""
	hello = str(ROOT / "tests" / "native" / "hello.doir")
	simd = str(ROOT / "tests" / "native" / "simd.doir")
	calls = str(ROOT / "tests" / "mizu" / "calls.doir")
	with tempfile.TemporaryDirectory() as tmp:
		tmp_path = pathlib.Path(tmp)
		cache_dir = tmp_path / "cache"
		work_dir = tmp_path / "work"
		work_dir.mkdir()
		env = os.environ.copy()
		env["DOIR_CACHE_DIR"] = str(cache_dir)

		results = {
			"hello_cold_ms": measure_command(["--no-cache", hello], str(work_dir), env, runs=3, warmup=0),
			"hello_warm_ms": measure_command([hello], str(work_dir), env, runs=5, warmup=1),
			"hello_check_warm_ms": measure_command(["check", hello], str(work_dir), env, runs=5, warmup=1),
			"simd_warm_ms": measure_command([simd], str(work_dir), env, runs=3, warmup=1),
			"calls_warm_ms": measure_command([calls], str(work_dir), env, runs=5, warmup=1),
			"binary_text_kb": measure_text_kb(DOIR),
		}

		auto_dir = tmp_path / "hdet_auto"
		mizu_dir = tmp_path / "hdet_mizu"
		auto_dir.mkdir()
		mizu_dir.mkdir()
		subprocess.run([str(DOIR), "--comptime-host=auto", hello], cwd=str(auto_dir), env=env, check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
		subprocess.run([str(DOIR), "--comptime-host=mizu", hello], cwd=str(mizu_dir), env=env, check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
		if (auto_dir / "program").read_bytes() != (mizu_dir / "program").read_bytes():
			sys.exit("cli_budget: H-Det mismatch between `--comptime-host=auto` and `--comptime-host=mizu` on hello.doir")
		return results


def main():
	"""Builds release `bin/doir` (unless `--no-build`) and enforces CLI latency and size budgets."""
	parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
	parser.add_argument("--no-build", action="store_true", help="skip rebuilding release bin/doir")
	parser.add_argument("--update-baseline", action="store_true", help="write measured baselines and budgets to tests/cli_budget.json")
	parsed = parser.parse_args()

	if not parsed.no_build:
		subprocess.run(
			["dub", "build", "--config=doir", "--build=release", "--compiler=ldc2"],
			cwd=str(ROOT),
			check=True,
		)
	if not DOIR.exists():
		sys.exit(f"cli_budget: {DOIR} is missing")

	measured = measure()
	if parsed.update_baseline:
		payload = {
			"schema_version": 1,
			"headroom_note": "CI budget = max(baseline * mult, baseline + floor) (2.0x latency, 1.15x binary .text size)",
			"metrics": {},
		}
		for key, _, mult, floor in METRICS:
			base = measured[key]
			payload["metrics"][key] = {
				"baseline": base,
				"budget_max": round(max(base * mult, base + floor), 2),
			}
		with open(BUDGET_JSON, "w", encoding="utf-8") as handle:
			json.dump(payload, handle, indent="\t")
			handle.write("\n")
		print(f"Updated {BUDGET_JSON}")

	with open(BUDGET_JSON, encoding="utf-8") as handle:
		spec = json.load(handle)

	failed = False
	print("\nDOIR CLI latency and binary-size budget:")
	print(f"  {'Metric':<28} | {'Measured':>10} | {'Baseline':>10} | {'Budget':>10} | Status")
	print("  " + "-" * 74)
	for key, label, _, _ in METRICS:
		actual = measured[key]
		entry = spec["metrics"][key]
		ok = actual <= entry["budget_max"]
		if not ok:
			failed = True
		status = "ok" if ok else "EXCEEDED"
		print(f"  {label:<28} | {actual:>10.2f} | {entry['baseline']:>10.2f} | {entry['budget_max']:>10.2f} | {status}")
	if failed:
		sys.exit("cli_budget: one or more metrics exceeded CI budget")


if __name__ == "__main__":
	main()
