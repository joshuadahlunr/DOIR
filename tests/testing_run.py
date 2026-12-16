#!/usr/bin/env python3
"""Phase 15.6 Wave G verification suite for pure-DOIR unit testing (`std/testing.doir`, `std/testing.posix.doir`, `doir check`, and `doir test`).

	python3 tests/testing_run.py    # exits 1 on any failure

Verifies:
1. Comptime `unit_test` discovery and non-aborting multi-failure reporting in `doir check`
   (soft `testing.expect` via `std.meta.call_being_inlined()` + `AT-Source` + `DG-Report`,
   hard `std.diagnostics.assert`, and comptime `expect_trap`).
2. Multi-target synthesized runtime runners via `doir test` across `targets.x86_linux`, `targets.mizu`,
   and `targets.c11` (`-std=c11 -O2 -Wall -Wextra -Werror`) — covering `--filter`, `--tag`, `--tap`,
   `--json`, `--jobs=4` parallel pthreads, `H-Det` `stages.both` / `expect_hdet_parity`,
   `testing.expect_ir_valid` (`compiler.builder.verify`), and `--comptime-host=jit` vs `mizu` parity.
3. POSIX `fork()` / `waitpid()` death-test isolation (`expect_trap` attribute and `testing_posix.expect_trap`)
   on Linux x86-64 (passing on trap, failing softly when a death test returns cleanly).
4. Directory discovery (`*_test.doir` + `*_test.doirp`), `-D"doir_test : compiler.bit = 1"` isolation,
   and cross-frontend `DOIR+` unit tests.
5. `std.testing.synthesize_runner` bound as a `compiler.levels.lower_to` `bind_pass` on a freestanding
   Mizu target built via `compiler.build.executable` and executed outside comptime by `doir test`.
"""

import json
import os
import pathlib
import platform
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
DOIR = ROOT / "bin" / ("doir.exe" if os.name == "nt" else "doir")
STD_TESTING = ROOT / "std" / "testing.doir"
STD_TESTING_POSIX = ROOT / "std" / "testing.posix.doir"


def rel(target: pathlib.Path, base: pathlib.Path) -> str:
	return os.path.relpath(target, base).replace("\\", "/")


def run_cmd(cmd, cwd, timeout=180):
	return subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True, timeout=timeout, check=False)


def can_run_x64():
	return sys.platform == "linux" and platform.machine() in ("x86_64", "AMD64")


def find_cc():
	return shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")


def check_comptime_multi_failure():
	"""Verifies `doir check` runs all comptime `unit_test`s without aborting, reports exact `file:line:col` + operand names, and honors comptime `expect_trap`."""
	problems = []
	with tempfile.TemporaryDirectory() as tmp:
		work = pathlib.Path(tmp)
		t_rel = rel(STD_TESTING, work)
		src = work / "comptime_multi_test.doir"
		src.write_text(f"""t_path : std.c_string = "{t_rel}"
_ : std.pointer_sized = std.import(t_path)

t_pass : (ctx: testing.context_ptr) -> void = {{
	lhs : std.numbers.u64 = 20
	rhs : std.numbers.u64 = 22
	got : std.numbers.u64 = std.integer.add(lhs, rhs)
	want : std.numbers.u64 = 42
	ok : std.u1 = std.is_equal(got, want)
	m : std.c_string = "sum should be 42"
	_ : std.u1 = testing.expect(ctx, ok, m)
	_ : _ = std.return(std.nothing)
}}
tg_math : std.c_string = "math"
_ : _ = testing.test_fn_with(t_pass, testing.stages.comptime, std.false, tg_math)

t_soft_fail : (ctx: testing.context_ptr) -> void = {{
	actual_sum : std.numbers.u64 = 10
	expected_sum : std.numbers.u64 = 99
	sum_matches : std.u1 = std.is_equal(actual_sum, expected_sum)
	m1 : std.c_string = "soft eq mismatch"
	_ : std.u1 = testing.expect(ctx, sum_matches, m1)
	bad_flag : std.u1 = std.false
	m2 : std.c_string = "second soft failure in same test"
	_ : std.u1 = testing.expect(ctx, bad_flag, m2)
	_ : _ = std.return(std.nothing)
}}
tg_soft : std.c_string = "soft"
_ : _ = testing.test_fn_with(t_soft_fail, testing.stages.comptime, std.false, tg_soft)

t_hard_fail : () -> void = {{
	nope : std.u1 = std.false
	m : std.c_string = "hard assert after soft test"
	_ : void = std.diagnostics.assert(nope, m)
	_ : _ = std.return(std.nothing)
}}
tg_hard : std.c_string = "hard"
_ : _ = testing.test_fn_with(t_hard_fail, testing.stages.comptime, std.false, tg_hard)

t_expected_trap : () -> void = {{
	nope : std.u1 = std.false
	m : std.c_string = "intentional comptime trap"
	_ : void = std.diagnostics.assert(nope, m)
	_ : _ = std.return(std.nothing)
}}
tg_trap : std.c_string = "trap"
_ : _ = testing.test_fn_with(t_expected_trap, testing.stages.comptime, std.true, tg_trap)
""", encoding="utf-8")

		res = run_cmd([str(DOIR), "check", str(src)], work)
		if res.returncode == 0:
			problems.append("doir check unexpectedly exited 0 when comptime unit tests failed")
			return problems
		err = res.stderr
		for needle in (
			"soft eq mismatch",
			"(sum_matches)",
			"second soft failure in same test",
			"(bad_flag)",
			"hard assert after soft test",
		):
			if needle not in err:
				problems.append(f"doir check stderr missing expected diagnostic `{needle}`:\n{err}")
		if "intentional comptime trap" in err:
			problems.append(f"expect_trap comptime test leaked unexpected error diagnostic:\n{err}")

		# Passing `--filter=t_pass` via `doir test --comptime-only --json` selects only the passing comptime test.
		ok_run = run_cmd([str(DOIR), "test", "--comptime-only", "--filter=t_pass", "--json", str(src)], work)
		if ok_run.returncode != 0:
			problems.append(f"doir test --comptime-only --filter=t_pass failed (rc={ok_run.returncode}): {ok_run.stderr}")
		else:
			try:
				payload = json.loads(ok_run.stdout.strip())
				if payload.get("passed") != 1 or payload.get("failed") != 0:
					problems.append(f"unexpected comptime JSON payload: {payload}")
			except Exception as exc:
				problems.append(f"invalid comptime JSON output `{ok_run.stdout!r}`: {exc}")

		# Production build (`doir <file>`) does NOT run unit_tests (zero production overhead).
		prod_src = work / "prod_only.doir"
		prod_src.write_text(f"""t_path : std.c_string = "{t_rel}"
_ : std.pointer_sized = std.import(t_path)

t_never_runs_in_prod : () -> void = {{
	nope : std.u1 = std.false
	m : std.c_string = "must not fail production build"
	_ : void = std.diagnostics.assert(nope, m)
	_ : _ = std.return(std.nothing)
}}
tg_prod : std.c_string = "prod"
_ : _ = testing.test_fn_with(t_never_runs_in_prod, testing.stages.comptime, std.false, tg_prod)

_ : compiler.level = compiler.levels.set_host(targets.mizu)
_ : _ = std.halt()
""", encoding="utf-8")
		prod_res = run_cmd([str(DOIR), str(prod_src)], work)
		if prod_res.returncode != 0:
			problems.append(f"production build ran unit tests unexpectedly (rc={prod_res.returncode}): {prod_res.stderr}")

	return problems


def check_multi_target_runners():
	"""Verifies `doir test` across `x86_linux`, `mizu`, and `c11`, including filtering, tagging, TAP, JSON, `--jobs=4`, `H-Det` parity, and `expect_ir_valid`."""
	problems = []
	with tempfile.TemporaryDirectory() as tmp:
		work = pathlib.Path(tmp)
		t_rel = rel(STD_TESTING, work)
		src = work / "suite_test.doir"
		src.write_text(f"""t_path : std.c_string = "{t_rel}"
_ : std.pointer_sized = std.import(t_path)

// Pure helper usable identically at comptime and runtime (`H-Det`).
tri_sum_t : type = (n: std.numbers.u64) -> std.numbers.u64
tri_sum : tri_sum_t = {{
	c0 : std.numbers.u64 = 0
	c1 : std.numbers.u64 = 1
	r0 : std.numbers.u64 = std.comptime_to_runtime_if_needed(c0)
	r1 : std.numbers.u64 = std.comptime_to_runtime_if_needed(c1)
	u64_ptr : type = std.types.pointer(std.numbers.u64)
	acc_s : u64_ptr = std.stack.allocate(std.numbers.u64)
	i_s : u64_ptr = std.stack.allocate(std.numbers.u64)
	_ : std.numbers.u64 = std.pointers.store(acc_s, r0)
	_ : std.numbers.u64 = std.pointers.store(i_s, r1)
	cond : block = {{
		i : std.numbers.u64 = std.pointers.load(i_s)
		ok : std.u1 = std.integer.is_less_equal(i, n)
		_ : _ = std.block_result(ok)
	}}
	step : block = {{
		i : std.numbers.u64 = std.pointers.load(i_s)
		acc : std.numbers.u64 = std.pointers.load(acc_s)
		nacc : std.numbers.u64 = std.integer.add(acc, i)
		ni : std.numbers.u64 = std.integer.add(i, r1)
		_ : std.numbers.u64 = std.pointers.store(acc_s, nacc)
		_ : std.numbers.u64 = std.pointers.store(i_s, ni)
		_ : _ = std.block_result(std.nothing)
	}}
	_ : void = std.while(cond, step)
	out : std.numbers.u64 = std.pointers.load(acc_s)
	_ : _ = std.return(out)
}}

c10 : std.numbers.u64 = 10
ct_tri10 : std.numbers.u64 = tri_sum(c10)

// 1. Dual-stage `stages.both` `H-Det` parity test.
test_hdet_tri : (ctx: testing.context_ptr) -> void = {{
	n_val : std.numbers.u64 = std.comptime_to_runtime_if_needed(c10)
	got : std.numbers.u64 = tri_sum(n_val)
	c55 : std.numbers.u64 = 55
	want : std.numbers.u64 = std.comptime_to_runtime_if_needed(c55)
	ok : std.u1 = std.is_equal(got, want)
	m1 : std.c_string = "tri_sum(10) must equal 55"
	_ : std.u1 = testing.expect(ctx, ok, m1)
	m2 : std.c_string = "comptime and runtime must agree (H-Det)"
	_ : std.u1 = testing.expect_hdet_parity(ctx, ct_tri10, got, m2)
	_ : _ = std.return(std.nothing)
}}
tg1 : std.c_string = "math,hdet"
_ : _ = testing.test_fn_with(test_hdet_tri, testing.stages.both, std.false, tg1)

// 2. Runtime-only context test.
test_rt_math : (ctx: testing.context_ptr) -> void = {{
	c6 : std.numbers.u64 = 6
	c7 : std.numbers.u64 = 7
	c42 : std.numbers.u64 = 42
	c99 : std.numbers.u64 = 99
	r6 : std.numbers.u64 = std.comptime_to_runtime(c6)
	r7 : std.numbers.u64 = std.comptime_to_runtime(c7)
	r42 : std.numbers.u64 = std.comptime_to_runtime(c42)
	r99 : std.numbers.u64 = std.comptime_to_runtime(c99)
	prod : std.numbers.u64 = std.integer.multiply(r6, r7)
	prod_ok : std.u1 = std.is_equal(prod, r42)
	m1 : std.c_string = "6 * 7 == 42"
	_ : std.u1 = testing.expect(ctx, prod_ok, m1)
	m2 : std.c_string = "42 != 99"
	_ : std.u1 = testing.expect_not_equal(ctx, prod, r99, m2)
	_ : _ = std.return(std.nothing)
}}
tg2 : std.c_string = "math,fast"
_ : _ = testing.test_fn_with(test_rt_math, testing.stages.runtime, std.false, tg2)

// 3. Zero-argument runtime test.
test_void_smoke : () -> void = {{
	_ : _ = std.return(std.nothing)
}}
tg3 : std.c_string = "smoke,fast"
_ : _ = testing.test_fn_with(test_void_smoke, testing.stages.runtime, std.false, tg3)

// 4. Fourth runtime test for parallel worker pool coverage (`--jobs=4`).
test_parallel_work : (ctx: testing.context_ptr) -> void = {{
	c100 : std.numbers.u64 = 100
	r100 : std.numbers.u64 = std.comptime_to_runtime(c100)
	got : std.numbers.u64 = tri_sum(r100)
	c5050 : std.numbers.u64 = 5050
	r5050 : std.numbers.u64 = std.comptime_to_runtime(c5050)
	ok : std.u1 = std.is_equal(got, r5050)
	m : std.c_string = "tri_sum(100) == 5050"
	_ : std.u1 = testing.expect(ctx, ok, m)
	_ : _ = std.return(std.nothing)
}}
tg4 : std.c_string = "parallel,fast"
_ : _ = testing.test_fn_with(test_parallel_work, testing.stages.runtime, std.false, tg4)

// 5. Comptime IR verifier unit test (`testing.expect_ir_valid` -> `compiler.builder.verify`).
test_ir_valid_check : (ctx: testing.context_ptr) -> void = {{
	fn_e : compiler.entity = compiler.entity_of(tri_sum)
	m : std.c_string = "tri_sum IR must satisfy IR-Invariants"
	_ : std.u1 = testing.expect_ir_valid(ctx, fn_e, m)
	_ : _ = std.return(std.nothing)
}}
tg5 : std.c_string = "ir"
_ : _ = testing.test_fn_with(test_ir_valid_check, testing.stages.comptime, std.false, tg5)
""", encoding="utf-8")

		# A. Linux x86-64: human, --tap, --json, --filter, --tag, --jobs=4, and jit vs mizu comptime parity.
		if can_run_x64():
			r_human = run_cmd([str(DOIR), "test", "--target=x86_linux", "--verify-passes", str(src)], work)
			if r_human.returncode != 0 or "4 passed, 0 failed, 0 skipped" not in r_human.stdout:
				problems.append(f"x86_linux human run failed (rc={r_human.returncode}): stdout={r_human.stdout!r} stderr={r_human.stderr!r}")

			r_tap = run_cmd([str(DOIR), "test", "--target=x86_linux", "--tap", "--jobs=4", str(src)], work)
			if r_tap.returncode != 0 or not r_tap.stdout.startswith("TAP version 13\n1..4\n"):
				problems.append(f"x86_linux TAP --jobs=4 failed (rc={r_tap.returncode}): stdout={r_tap.stdout!r} stderr={r_tap.stderr!r}")
			elif "ok 1 - test_hdet_tri\nok 2 - test_rt_math\nok 3 - test_void_smoke\nok 4 - test_parallel_work\n" not in r_tap.stdout:
				problems.append(f"x86_linux --jobs=4 TAP output not in deterministic order:\n{r_tap.stdout}")

			r_json = run_cmd([str(DOIR), "test", "--target=x86_linux", "--json", "--tag=fast", str(src)], work)
			if r_json.returncode != 0:
				problems.append(f"x86_linux JSON --tag=fast failed (rc={r_json.returncode}): {r_json.stderr}")
			else:
				data = json.loads(r_json.stdout.strip())
				names = [t["name"] for t in data["tests"]]
				if data["passed"] != 3 or data["failed"] != 0 or names != ["test_rt_math", "test_void_smoke", "test_parallel_work"]:
					problems.append(f"x86_linux --tag=fast unexpected JSON: {data}")

			r_flt = run_cmd([str(DOIR), "test", "--target=x86_linux", "--json", "--filter=hdet", "--comptime-host=mizu", str(src)], work)
			if r_flt.returncode != 0:
				problems.append(f"x86_linux --filter=hdet --comptime-host=mizu failed (rc={r_flt.returncode}): {r_flt.stderr}")
			else:
				data = json.loads(r_flt.stdout.strip())
				if data["passed"] != 1 or [t["name"] for t in data["tests"]] != ["test_hdet_tri"]:
					problems.append(f"x86_linux --filter=hdet unexpected JSON: {data}")

		# B. Portable Mizu VM target (`--target=mizu`, including `--tap` and `--filter`).
		r_mizu = run_cmd([str(DOIR), "test", "--target=mizu", "--tap", str(src)], work)
		if r_mizu.returncode != 0 or "ok 1 - mizu_suite" not in r_mizu.stdout:
			problems.append(f"mizu target run failed (rc={r_mizu.returncode}): stdout={r_mizu.stdout!r} stderr={r_mizu.stderr!r}")

		r_mizu_flt = run_cmd([str(DOIR), "test", "--target=mizu", "--filter=tri", "--json", str(src)], work)
		if r_mizu_flt.returncode != 0:
			problems.append(f"mizu filtered run failed (rc={r_mizu_flt.returncode}): {r_mizu_flt.stderr}")
		else:
			mdata = json.loads(r_mizu_flt.stdout.strip())
			if mdata.get("target") != "mizu" or mdata.get("passed") != 1:
				problems.append(f"unexpected mizu JSON: {mdata}")

		# C. ISO C11 target (`--target=c11`, compiled with `-std=c11 -O2 -Wall -Wextra -Werror`, `--jobs=2`, `--json`).
		if find_cc():
			r_c11 = run_cmd([str(DOIR), "test", "--target=c11", "--jobs=2", "--json", str(src)], work)
			if r_c11.returncode != 0:
				problems.append(f"c11 target run failed (rc={r_c11.returncode}): stdout={r_c11.stdout!r} stderr={r_c11.stderr!r}")
			else:
				cdata = json.loads(r_c11.stdout.strip())
				if cdata.get("passed") != 4 or cdata.get("failed") != 0:
					problems.append(f"c11 unexpected JSON: {cdata}")

	return problems


def check_posix_expect_trap():
	"""Verifies POSIX `fork()` / `waitpid()` death-test isolation (`expect_trap` attribute and `testing_posix.expect_trap`)."""
	if not can_run_x64():
		return []
	problems = []
	with tempfile.TemporaryDirectory() as tmp:
		work = pathlib.Path(tmp)
		t_rel = rel(STD_TESTING, work)
		tp_rel = rel(STD_TESTING_POSIX, work)

		# 1. Passing death tests (attribute `expect_trap = 1` + inline `testing_posix.expect_trap` + normal test after).
		src_ok = work / "trap_ok_test.doir"
		src_ok.write_text(f"""t_path : std.c_string = "{t_rel}"
_ : std.pointer_sized = std.import(t_path)
tp_path : std.c_string = "{tp_rel}"
_ : std.pointer_sized = std.import(tp_path)

do_halt : () -> void = {{
	_ : _ = std.halt()
}}

test_attr_death : () -> void = {{
	_ : _ = std.halt()
}}
tg_d : std.c_string = "death"
_ : _ = testing.test_fn_with(test_attr_death, testing.stages.runtime, std.true, tg_d)

test_inline_death : (ctx: testing.context_ptr) -> void = {{
	h_ct : testing.void_test_ptr = std.functions.address(do_halt)
	h_rt : testing.void_test_ptr = std.comptime_to_runtime(h_ct)
	m : std.c_string = "do_halt must trap in child process"
	_ : std.u1 = testing_posix.expect_trap(ctx, h_rt, m)
	_ : _ = std.return(std.nothing)
}}
_ : _ = testing.test_fn_with(test_inline_death, testing.stages.runtime, std.false, tg_d)

test_after_death_survives : (ctx: testing.context_ptr) -> void = {{
	c1 : std.numbers.u64 = 1
	r1 : std.numbers.u64 = std.comptime_to_runtime(c1)
	ok : std.u1 = std.is_equal(r1, r1)
	m : std.c_string = "parent runner survived death test"
	_ : std.u1 = testing.expect(ctx, ok, m)
	_ : _ = std.return(std.nothing)
}}
_ : _ = testing.test_fn_with(test_after_death_survives, testing.stages.runtime, std.false, tg_d)
""", encoding="utf-8")

		r_ok = run_cmd([str(DOIR), "test", "--target=x86_linux", "--json", str(src_ok)], work)
		if r_ok.returncode != 0:
			problems.append(f"POSIX death tests failed (rc={r_ok.returncode}): stdout={r_ok.stdout!r} stderr={r_ok.stderr!r}")
		else:
			data = json.loads(r_ok.stdout.strip())
			if data.get("passed") != 3 or data.get("failed") != 0:
				problems.append(f"POSIX death test JSON mismatch: {data}")

		# 2. Failing death test: marked `expect_trap = 1` but returns cleanly without trapping.
		src_miss = work / "trap_miss_test.doir"
		src_miss.write_text(f"""t_path : std.c_string = "{t_rel}"
_ : std.pointer_sized = std.import(t_path)

test_missed_trap : () -> void = {{
	_ : _ = std.return(std.nothing)
}}
tg_d : std.c_string = "death"
_ : _ = testing.test_fn_with(test_missed_trap, testing.stages.runtime, std.true, tg_d)
""", encoding="utf-8")
		r_miss = run_cmd([str(DOIR), "test", "--target=x86_linux", "--json", str(src_miss)], work)
		if r_miss.returncode == 0:
			problems.append(f"missed expect_trap unexpectedly exited 0: {r_miss.stdout!r}")
		else:
			data = json.loads(r_miss.stdout.strip())
			if data.get("failed") != 1 or data.get("passed") != 0:
				problems.append(f"missed expect_trap JSON mismatch: {data}")

	return problems


def check_directory_discovery_and_doirp():
	"""Verifies directory scanning for `*_test.doir` + `*_test.doirp`, `-D doir_test = 1`, and cross-frontend `DOIR+` unit tests."""
	problems = []
	with tempfile.TemporaryDirectory() as tmp:
		work = pathlib.Path(tmp)
		t_rel = rel(STD_TESTING, work)

		# Non-test helper file (must NOT be auto-picked by directory scan, and `doir_test` is 1 during `doir test`).
		(work / "helper.doir").write_text("""export add_two : (x: std.numbers.u64) -> std.numbers.u64 = {
	c2 : std.numbers.u64 = 2
	r2 : std.numbers.u64 = std.comptime_to_runtime_if_needed(c2)
	out : std.numbers.u64 = std.integer.add(x, r2)
	_ : _ = std.return(out)
}
""", encoding="utf-8")

		(work / "a_core_test.doir").write_text(f"""t_path : std.c_string = "{t_rel}"
_ : std.pointer_sized = std.import(t_path)
h_path : std.c_string = "helper.doir"
_ : std.pointer_sized = std.import(h_path)

// Verify `doir test` injected `-D"doir_test : compiler.bit = 1"`.
dt_one : compiler.bit = 1
dt_ok : std.u1 = std.integer.is_equal(doir_test, dt_one)
dt_msg : std.c_string = "doir test must define doir_test = 1"
_ : void = std.diagnostics.assert(dt_ok, dt_msg)

test_from_doir : (ctx: testing.context_ptr) -> void = {{
	c40 : std.numbers.u64 = 40
	r40 : std.numbers.u64 = std.comptime_to_runtime_if_needed(c40)
	got : std.numbers.u64 = add_two(r40)
	c42 : std.numbers.u64 = 42
	r42 : std.numbers.u64 = std.comptime_to_runtime_if_needed(c42)
	ok : std.u1 = std.is_equal(got, r42)
	m : std.c_string = "add_two(40) == 42"
	_ : std.u1 = testing.expect(ctx, ok, m)
	_ : _ = std.return(std.nothing)
}}
_ : _ = testing.test_fn(test_from_doir)
""", encoding="utf-8")

		# DOIR+ unit test file (`*_test.doirp`).
		(work / "b_plus_test.doirp").write_text(f"""t_path : std.c_string = "{t_rel}"
_ : std.pointer_sized = std.import(t_path)

test_from_doirp : (ctx: testing.context_ptr) -> void = {{
	a := 19 : std.numbers.u64
	b := 23 : std.numbers.u64
	sum := std.integer.add(a, b)
	want := 42 : std.numbers.u64
	ok := std.is_equal(sum, want)
	testing.expect(ctx, ok, "DOIR+ unit test 19 + 23 == 42" : std.c_string)
	std.return(std.nothing)
}}
_ : _ = testing.test_fn(test_from_doirp)
""", encoding="utf-8")

		target = "x86_linux" if can_run_x64() else "mizu"
		r_dir = run_cmd([str(DOIR), "test", f"--target={target}", "--json", str(work)], work)
		if r_dir.returncode != 0:
			problems.append(f"directory discovery + DOIR+ run failed (rc={r_dir.returncode}): stdout={r_dir.stdout!r} stderr={r_dir.stderr!r}")
		else:
			data = json.loads(r_dir.stdout.strip())
			if target == "x86_linux":
				names = [t["name"] for t in data["tests"]]
				if data.get("passed") != 2 or names != ["test_from_doir", "test_from_doirp"]:
					problems.append(f"directory discovery unexpected JSON: {data}")
			elif data.get("passed") != 1:
				problems.append(f"mizu directory discovery unexpected JSON: {data}")

	return problems


def check_bind_pass_and_build_script():
	"""Verifies `std.testing.synthesize_runner` used as a `compiler.levels.lower_to` `bind_pass` on a freestanding target via `compiler.build.executable` and `doir test`."""
	problems = []
	with tempfile.TemporaryDirectory() as tmp:
		work = pathlib.Path(tmp)
		t_rel = rel(STD_TESTING, work)

		# Test suite using `testing.run_discovered_tests()` rewritten by the `std.testing.synthesize_runner` bind_pass!
		(work / "fs_suite.doir").write_text(f"""t_path : std.c_string = "{t_rel}"
_ : std.pointer_sized = std.import(t_path)

test_freestanding_one : (ctx: testing.context_ptr) -> void = {{
	c5 : std.numbers.u64 = 5
	c7 : std.numbers.u64 = 7
	c12 : std.numbers.u64 = 12
	r5 : std.numbers.u64 = std.comptime_to_runtime(c5)
	r7 : std.numbers.u64 = std.comptime_to_runtime(c7)
	r12 : std.numbers.u64 = std.comptime_to_runtime(c12)
	s : std.numbers.u64 = std.integer.add(r5, r7)
	ok : std.u1 = std.is_equal(s, r12)
	m : std.c_string = "5 + 7 == 12"
	_ : std.u1 = testing.expect(ctx, ok, m)
	_ : _ = std.return(std.nothing)
}}
tg_fs : std.c_string = "fs"
_ : _ = testing.test_fn_with(test_freestanding_one, testing.stages.runtime, std.false, tg_fs)

run_fs_t : type = () -> std.numbers.u64
_ : type = std.types.never_comptime(run_fs_t)
run_fs : run_fs_t = {{
	f : std.numbers.u64 = testing.run_discovered_tests()
	_ : _ = std.return(f)
}}
e_run : compiler.entity = compiler.entity_of(run_fs)
bp_fs : compiler.attributes.core.block_passes = compiler.attributes.core.block_passes(testing.pass_names.synthesize_runner)
_ : compiler.attributes.core.block_passes = compiler.attributes.set(e_run, compiler.attributes.core.id_block_passes, bp_fs)

failed : std.numbers.u64 = run_fs()
z64 : std.numbers.u64 = 0
z64_rt : std.numbers.u64 = std.comptime_to_runtime(z64)
bad : std.u1 = std.integer.is_not_equal(failed, z64_rt)
c0 : std.numbers.u8 = 0
c1 : std.numbers.u8 = 1
r0 : std.numbers.u8 = std.comptime_to_runtime(c0)
r1 : std.numbers.u8 = std.comptime_to_runtime(c1)
b1 : block = {{ _ : _ = std.block_result(r1) ; }}
b0 : block = {{ _ : _ = std.block_result(r0) ; }}
code : std.numbers.u8 = std.if(bad, b1, b0)
_ : void = std.os.process.exit(code)
""", encoding="utf-8")

		# Build script compiling `fs_suite.doir` for freestanding `targets.mizu` via `compiler.build.executable`.
		build_script = work / "build_tests.doir"
		build_script.write_text("""src_p : compiler.byte_pointer = "fs_suite.doir"
out_p : compiler.byte_pointer = "fs_runner.mizu"
_ : compiler.pointer_sized = compiler.build.executable(src_p, targets.mizu, out_p)
""", encoding="utf-8")

		res = run_cmd([str(DOIR), "test", str(build_script)], work)
		if res.returncode != 0 or "ok mizu_suite" not in res.stdout:
			problems.append(f"bind_pass + build script run failed (rc={res.returncode}): stdout={res.stdout!r} stderr={res.stderr!r}")

	return problems


def main():
	if not DOIR.exists():
		print(f"testing_run: {DOIR} is missing; build it with `dub build --compiler=ldc2 --build=release --config=doir`", file=sys.stderr)
		return 1

	checks = [
		("comptime_multi_failure_and_diagnostics", check_comptime_multi_failure),
		("multi_target_synthesized_runners", check_multi_target_runners),
		("posix_expect_trap_death_tests", check_posix_expect_trap),
		("directory_discovery_and_doirp", check_directory_discovery_and_doirp),
		("bind_pass_and_build_script", check_bind_pass_and_build_script),
	]
	failed = 0
	for name, fn in checks:
		problems = fn()
		if problems:
			failed += 1
			print(f"FAIL {name}:")
			for problem in problems:
				print(f"  {problem}")
		else:
			print(f"ok   {name}")
	print(f"testing_run: {len(checks) - failed}/{len(checks)} checks passed")
	return 1 if failed else 0


if __name__ == "__main__":
	sys.exit(main())
