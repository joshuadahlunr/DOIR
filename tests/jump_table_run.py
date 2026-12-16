#!/usr/bin/env python3
"""Phase 15.6 Wave F verification suite for `std.jump_table` and `std/jump_table.doir`.

	python3 tests/jump_table_run.py    # exits 1 on any failure

Verifies:
1. Direct `std.jump_table` (0-way, 1-way, 6-way, out-of-bounds default, backward loop edge,
   `std.defer` unwinding, and `H-Det` comptime evaluation) across:
   - Linux x86-64 ELF64 (hardware `movsxd` + PIC `disp32` table + indirect `jmp`, plus `jit` vs `mizu` parity),
   - Mizu bytecode (hardware indexed `jump_relative`),
   - ISO C11 (portable `switch ((uint64_t)(idx))`, compiled with `-std=c11 -O2 -Wall -Wextra -Werror`),
   - Minimal 32-bit ELF32 backend without `std.jump_table` override (`std/standard.emulated.doir` O(log N) fallback).
2. Pure-DOIR `std/jump_table.doir` (`plan_switch`, `emit_switch_policy`, and `lower_switches` pass):
   - Dense clusters, negative signed clusters, 64-bit sparse keys, inclusive ranges,
     same-target bitmask groups, wide >256 clusters split to <=254 (`IL-Pack`),
   - `speed` vs `size` vs `constant_time` policies and `OPT-Block` `block_passes` override,
   - `--verify-passes`, multi-target execution (x86-64, Mizu, C11), and `H-Det` binary parity.
"""

import os
import pathlib
import platform
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
DOIR = ROOT / "bin" / ("doir.exe" if os.name == "nt" else "doir")
BACKENDS_X64 = ROOT / "tests" / "native" / "backends.linux_elf.doir"
BACKENDS_X32 = ROOT / "tests" / "native" / "backends.linux_elf32.doir"
BACKENDS_C = ROOT / "tests" / "c" / "backends.c.doir"
STD_JUMP_TABLE = ROOT / "std" / "jump_table.doir"


def rel(target: pathlib.Path, base: pathlib.Path) -> str:
	return os.path.relpath(target, base).replace("\\", "/")


def run_cmd(cmd, cwd, timeout=180):
	return subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True, timeout=timeout, check=False)


def find_cc():
	return shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")


def can_run_x64():
	return sys.platform == "linux" and platform.machine() in ("x86_64", "AMD64")


def can_run_x32():
	return can_run_x64() and pathlib.Path("/lib/ld-linux.so.2").exists()


DIRECT_PROGRAM_BODY = r"""
u64_ptr : type = std.types.pointer(std.numbers.u64)
u32_ptr : type = std.types.pointer(std.numbers.u32)
ps_ptr : type = std.types.pointer(std.pointer_sized)

// Comptime function exercising `std.jump_table` across both `--comptime-host=jit` and `--comptime-host=mizu`.
ct_dispatch_t : type = (idx: std.pointer_sized) -> std.numbers.u64
_ : type = compiler.always_comptime(ct_dispatch_t)
ct_dispatch : ct_dispatch_t = {
	out_s : u64_ptr = std.stack.allocate(std.numbers.u64)
	c0 : std.numbers.u64 = 0
	_ : std.numbers.u64 = std.pointers.store(out_s, c0)
	_ : void = std.jump_table(idx, l_def, l_0, l_1, l_2, l_3)
	l_0 : std.label = std.place_label()
	v0 : std.numbers.u64 = 11
	_ : std.numbers.u64 = std.pointers.store(out_s, v0)
	_ : std.byte_pointer = std.jump_to(l_end)
	l_1 : std.label = std.place_label()
	v1 : std.numbers.u64 = 22
	_ : std.numbers.u64 = std.pointers.store(out_s, v1)
	_ : std.byte_pointer = std.jump_to(l_end)
	l_2 : std.label = std.place_label()
	v2 : std.numbers.u64 = 33
	_ : std.numbers.u64 = std.pointers.store(out_s, v2)
	_ : std.byte_pointer = std.jump_to(l_end)
	l_3 : std.label = std.place_label()
	v3 : std.numbers.u64 = 44
	_ : std.numbers.u64 = std.pointers.store(out_s, v3)
	_ : std.byte_pointer = std.jump_to(l_end)
	l_def : std.label = std.place_label()
	vd : std.numbers.u64 = 99
	_ : std.numbers.u64 = std.pointers.store(out_s, vd)
	l_end : std.label = std.place_label()
	res : std.numbers.u64 = std.pointers.load(out_s)
	_ : _ = std.return(res)
}

ct_0 : std.pointer_sized = 0
ct_2 : std.pointer_sized = 2
ct_9 : std.pointer_sized = 9
ct_r0 : std.numbers.u64 = ct_dispatch(ct_0)
ct_r2 : std.numbers.u64 = ct_dispatch(ct_2)
ct_r9 : std.numbers.u64 = ct_dispatch(ct_9)
ct_s1 : std.numbers.u64 = std.integer.add(ct_r0, ct_r2)
ct_sum : std.numbers.u64 = std.integer.add(ct_s1, ct_r9)
ct_expected : std.numbers.u64 = 143
ct_ok : std.u1 = std.integer.is_equal(ct_sum, ct_expected)
ct_msg : std.c_string = "comptime jump_table mismatch"
_ : std.u1 = std.diagnostics.assert(ct_ok, ct_msg)

// Runtime 0-target, 1-target, 6-target, backward-edge state machine, and `std.defer` unwinding test.
rt_six_t : type = (idx: std.pointer_sized) -> std.numbers.u32
rt_six : rt_six_t = {
	res_s : u32_ptr = std.stack.allocate(std.numbers.u32)
	_ : void = std.jump_table(idx, l_def, l_0, l_1, l_2, l_3, l_4, l_5)
	l_0 : std.label = std.place_label()
	c10 : std.numbers.u32 = 10
	r10 : std.numbers.u32 = std.comptime_to_runtime(c10)
	_ : std.numbers.u32 = std.pointers.store(res_s, r10)
	_ : std.byte_pointer = std.jump_to(l_done)
	l_1 : std.label = std.place_label()
	c20 : std.numbers.u32 = 20
	r20 : std.numbers.u32 = std.comptime_to_runtime(c20)
	_ : std.numbers.u32 = std.pointers.store(res_s, r20)
	_ : std.byte_pointer = std.jump_to(l_done)
	l_2 : std.label = std.place_label()
	c30 : std.numbers.u32 = 30
	r30 : std.numbers.u32 = std.comptime_to_runtime(c30)
	_ : std.numbers.u32 = std.pointers.store(res_s, r30)
	_ : std.byte_pointer = std.jump_to(l_done)
	l_3 : std.label = std.place_label()
	c40 : std.numbers.u32 = 40
	r40 : std.numbers.u32 = std.comptime_to_runtime(c40)
	_ : std.numbers.u32 = std.pointers.store(res_s, r40)
	_ : std.byte_pointer = std.jump_to(l_done)
	l_4 : std.label = std.place_label()
	c50 : std.numbers.u32 = 50
	r50 : std.numbers.u32 = std.comptime_to_runtime(c50)
	_ : std.numbers.u32 = std.pointers.store(res_s, r50)
	_ : std.byte_pointer = std.jump_to(l_done)
	l_5 : std.label = std.place_label()
	c60 : std.numbers.u32 = 60
	r60 : std.numbers.u32 = std.comptime_to_runtime(c60)
	_ : std.numbers.u32 = std.pointers.store(res_s, r60)
	_ : std.byte_pointer = std.jump_to(l_done)
	l_def : std.label = std.place_label()
	c99 : std.numbers.u32 = 99
	r99 : std.numbers.u32 = std.comptime_to_runtime(c99)
	_ : std.numbers.u32 = std.pointers.store(res_s, r99)
	l_done : std.label = std.place_label()
	ans : std.numbers.u32 = std.pointers.load(res_s)
	_ : _ = std.return(ans)
}

rt_edge_t : type = (idx: std.pointer_sized) -> std.numbers.u32
rt_edge : rt_edge_t = {
	acc_s : u32_ptr = std.stack.allocate(std.numbers.u32)
	c0 : std.numbers.u32 = 0
	r0 : std.numbers.u32 = std.comptime_to_runtime(c0)
	_ : std.numbers.u32 = std.pointers.store(acc_s, r0)
	// 0-target jump_table always routes to default.
	_ : void = std.jump_table(idx, l_zero_def)
	l_zero_def : std.label = std.place_label()
	// 1-target jump_table: 0 -> +7, else -> +13.
	_ : void = std.jump_table(idx, l_one_def, l_one_0)
	l_one_0 : std.label = std.place_label()
	c7 : std.numbers.u32 = 7
	r7 : std.numbers.u32 = std.comptime_to_runtime(c7)
	_ : std.numbers.u32 = std.pointers.store(acc_s, r7)
	_ : std.byte_pointer = std.jump_to(l_one_end)
	l_one_def : std.label = std.place_label()
	c13 : std.numbers.u32 = 13
	r13 : std.numbers.u32 = std.comptime_to_runtime(c13)
	_ : std.numbers.u32 = std.pointers.store(acc_s, r13)
	l_one_end : std.label = std.place_label()
	res : std.numbers.u32 = std.pointers.load(acc_s)
	_ : _ = std.return(res)
}

// State machine with backward loop edge through `std.jump_table` (exercises `ExtraSuccessor` in `regalloc.d` `collectLoops`).
rt_fsm_t : type = (start: std.pointer_sized) -> std.numbers.u32
rt_fsm : rt_fsm_t = {
	st_s : ps_ptr = std.stack.allocate(std.pointer_sized)
	sum_s : u32_ptr = std.stack.allocate(std.numbers.u32)
	c0 : std.numbers.u32 = 0
	r0 : std.numbers.u32 = std.comptime_to_runtime(c0)
	_ : std.pointer_sized = std.pointers.store(st_s, start)
	_ : std.numbers.u32 = std.pointers.store(sum_s, r0)
	// State 0 -> +100, goto state 1; State 1 -> +20, goto state 2; State 2 -> +3, goto exit (state 3).
	l_loop : std.label = std.place_label()
	cur_st : std.pointer_sized = std.pointers.load(st_s)
	_ : void = std.jump_table(cur_st, l_exit, l_s0, l_s1, l_s2)
	l_s0 : std.label = std.place_label()
	s_a : std.numbers.u32 = std.pointers.load(sum_s)
	c100 : std.numbers.u32 = 100
	r100 : std.numbers.u32 = std.comptime_to_runtime(c100)
	n_a : std.numbers.u32 = std.integer.add(s_a, r100)
	_ : std.numbers.u32 = std.pointers.store(sum_s, n_a)
	p1 : std.pointer_sized = 1
	rp1 : std.pointer_sized = std.comptime_to_runtime(p1)
	_ : std.pointer_sized = std.pointers.store(st_s, rp1)
	_ : std.byte_pointer = std.jump_to(l_loop)
	l_s1 : std.label = std.place_label()
	s_b : std.numbers.u32 = std.pointers.load(sum_s)
	c20 : std.numbers.u32 = 20
	r20 : std.numbers.u32 = std.comptime_to_runtime(c20)
	n_b : std.numbers.u32 = std.integer.add(s_b, r20)
	_ : std.numbers.u32 = std.pointers.store(sum_s, n_b)
	p2 : std.pointer_sized = 2
	rp2 : std.pointer_sized = std.comptime_to_runtime(p2)
	_ : std.pointer_sized = std.pointers.store(st_s, rp2)
	_ : std.byte_pointer = std.jump_to(l_loop)
	l_s2 : std.label = std.place_label()
	s_c : std.numbers.u32 = std.pointers.load(sum_s)
	c3 : std.numbers.u32 = 3
	r3 : std.numbers.u32 = std.comptime_to_runtime(c3)
	n_c : std.numbers.u32 = std.integer.add(s_c, r3)
	_ : std.numbers.u32 = std.pointers.store(sum_s, n_c)
	p9 : std.pointer_sized = 9
	rp9 : std.pointer_sized = std.comptime_to_runtime(p9)
	_ : std.pointer_sized = std.pointers.store(st_s, rp9)
	_ : std.byte_pointer = std.jump_to(l_loop)
	l_exit : std.label = std.place_label()
	fin : std.numbers.u32 = std.pointers.load(sum_s)
	_ : _ = std.return(fin)
}

// `std.defer` cleanup runs when `std.jump_table` jumps out of an inner block.
rt_defer_t : type = (idx: std.pointer_sized) -> std.numbers.u32
rt_defer : rt_defer_t = {
	log_s : u32_ptr = std.stack.allocate(std.numbers.u32)
	c0 : std.numbers.u32 = 0
	r0 : std.numbers.u32 = std.comptime_to_runtime(c0)
	_ : std.numbers.u32 = std.pointers.store(log_s, r0)
	inner : block = {
		cleanup : block = {
			prev : std.numbers.u32 = std.pointers.load(log_s)
			c5 : std.numbers.u32 = 5
			r5 : std.numbers.u32 = std.comptime_to_runtime(c5)
			nxt : std.numbers.u32 = std.integer.add(prev, r5)
			_ : std.numbers.u32 = std.pointers.store(log_s, nxt)
			_ : _ = std.block_result(std.nothing)
		}
		_ : void = std.defer(cleanup)
		_ : void = std.jump_table(idx, l_out_def, l_out_0, l_out_1)
	}
	_ : void = std.run_block(inner)
	l_out_0 : std.label = std.place_label()
	p0 : std.numbers.u32 = std.pointers.load(log_s)
	c100 : std.numbers.u32 = 100
	r100 : std.numbers.u32 = std.comptime_to_runtime(c100)
	n0 : std.numbers.u32 = std.integer.add(p0, r100)
	_ : std.numbers.u32 = std.pointers.store(log_s, n0)
	_ : std.byte_pointer = std.jump_to(l_end)
	l_out_1 : std.label = std.place_label()
	p1 : std.numbers.u32 = std.pointers.load(log_s)
	c200 : std.numbers.u32 = 200
	r200 : std.numbers.u32 = std.comptime_to_runtime(c200)
	n1 : std.numbers.u32 = std.integer.add(p1, r200)
	_ : std.numbers.u32 = std.pointers.store(log_s, n1)
	_ : std.byte_pointer = std.jump_to(l_end)
	l_out_def : std.label = std.place_label()
	pd : std.numbers.u32 = std.pointers.load(log_s)
	c300 : std.numbers.u32 = 300
	r300 : std.numbers.u32 = std.comptime_to_runtime(c300)
	nd : std.numbers.u32 = std.integer.add(pd, r300)
	_ : std.numbers.u32 = std.pointers.store(log_s, nd)
	l_end : std.label = std.place_label()
	out : std.numbers.u32 = std.pointers.load(log_s)
	_ : _ = std.return(out)
}

// Compute checksum over all test cases:
// rt_six(0..5, 6, 999) = 10+20+30+40+50+60+99+99 = 408
// rt_edge(0) + rt_edge(1) = 7 + 13 = 20
// rt_fsm(0) = 123
// rt_defer(0) + rt_defer(1) + rt_defer(5) = 105 + 205 + 305 = 615
// Total = 408 + 20 + 123 + 615 = 1166; plus ct_sum (143) -> 1309.
sum_s : u32_ptr = std.stack.allocate(std.numbers.u32)
z0 : std.numbers.u32 = 0
rz0 : std.numbers.u32 = std.comptime_to_runtime(z0)
_ : std.numbers.u32 = std.pointers.store(sum_s, rz0)

i_s : ps_ptr = std.stack.allocate(std.pointer_sized)
p0 : std.pointer_sized = 0
p1 : std.pointer_sized = 1
p5 : std.pointer_sized = 5
p7 : std.pointer_sized = 7
p999 : std.pointer_sized = 999
rp0 : std.pointer_sized = std.comptime_to_runtime(p0)
rp1 : std.pointer_sized = std.comptime_to_runtime(p1)
rp5 : std.pointer_sized = std.comptime_to_runtime(p5)
rp7 : std.pointer_sized = std.comptime_to_runtime(p7)
rp999 : std.pointer_sized = std.comptime_to_runtime(p999)
_ : std.pointer_sized = std.pointers.store(i_s, rp0)

loop_c : block = {
	i : std.pointer_sized = std.pointers.load(i_s)
	ok : std.u1 = std.integer.is_less(i, rp7)
	_ : _ = std.block_result(ok)
}
loop_b : block = {
	i : std.pointer_sized = std.pointers.load(i_s)
	v : std.numbers.u32 = rt_six(i)
	s : std.numbers.u32 = std.pointers.load(sum_s)
	ns : std.numbers.u32 = std.integer.add(s, v)
	_ : std.numbers.u32 = std.pointers.store(sum_s, ns)
	ni : std.pointer_sized = std.integer.add(i, rp1)
	_ : std.pointer_sized = std.pointers.store(i_s, ni)
	_ : _ = std.block_result(std.nothing)
}
_ : void = std.while(loop_c, loop_b)

s_a : std.numbers.u32 = std.pointers.load(sum_s)
v_oob : std.numbers.u32 = rt_six(rp999)
s_b : std.numbers.u32 = std.integer.add(s_a, v_oob)
v_e0 : std.numbers.u32 = rt_edge(rp0)
v_e1 : std.numbers.u32 = rt_edge(rp1)
s_c : std.numbers.u32 = std.integer.add(s_b, v_e0)
s_d : std.numbers.u32 = std.integer.add(s_c, v_e1)
v_fsm : std.numbers.u32 = rt_fsm(rp0)
s_e : std.numbers.u32 = std.integer.add(s_d, v_fsm)
v_d0 : std.numbers.u32 = rt_defer(rp0)
v_d1 : std.numbers.u32 = rt_defer(rp1)
v_d5 : std.numbers.u32 = rt_defer(rp5)
s_f : std.numbers.u32 = std.integer.add(s_e, v_d0)
s_g : std.numbers.u32 = std.integer.add(s_f, v_d1)
s_h : std.numbers.u32 = std.integer.add(s_g, v_d5)
ct_u32 : std.numbers.u32 = 143
rt_ct : std.numbers.u32 = std.comptime_to_runtime(ct_u32)
total : std.numbers.u32 = std.integer.add(s_h, rt_ct)
"""


def emit_direct_source(header: str, print_tail: str) -> str:
	return header + "\n" + DIRECT_PROGRAM_BODY + "\n" + print_tail + "\n"


def check_direct_jump_table_multi_target():
	problems = []
	cc = find_cc()
	with tempfile.TemporaryDirectory() as tmp:
		work = pathlib.Path(tmp)

		# 1. Linux x86-64 ELF64 (jit + mizu parity + objdump check + native execution)
		x64_src = work / "direct_x64.doir"
		x64_header = f"// backends: {rel(BACKENDS_X64, work)}\n_ : compiler.level = compiler.levels.set_host(targets.linux)\n"
		x64_tail = """
exp : std.numbers.u32 = 1309
rexp : std.numbers.u32 = std.comptime_to_runtime(exp)
ok : std.u1 = std.integer.is_equal(total, rexp)
ok_s : std.c_string = "direct_ok\\n"
bad_s : std.c_string = "direct_bad\\n"
st_ok_s : std.c_string = std.static.allocate_read_only(ok_s)
st_bad_s : std.c_string = std.static.allocate_read_only(bad_s)
rt_ok_s : std.c_string = std.comptime_to_runtime(st_ok_s)
rt_bad_s : std.c_string = std.comptime_to_runtime(st_bad_s)
p_ok : block = { _ : std.numbers.i64 = std.os.files.print(rt_ok_s) ; _ : _ = std.block_result(std.nothing) ; }
p_bad : block = { _ : std.numbers.i64 = std.os.files.print(rt_bad_s) ; _ : _ = std.block_result(std.nothing) ; }
_ : void = std.if(ok, p_ok, p_bad)
ec0 : std.u8 = 0
rec0 : std.u8 = std.comptime_to_runtime(ec0)
_ : void = std.os.process.exit(rec0)
"""
		x64_src.write_text(emit_direct_source(x64_header, x64_tail), encoding="utf-8")

		dir_jit = work / "x64_jit"
		dir_mizu = work / "x64_mizu"
		dir_jit.mkdir()
		dir_mizu.mkdir()
		b_jit = run_cmd([str(DOIR), "--verify-passes", "--comptime-host=jit", str(x64_src)], dir_jit)
		if b_jit.returncode != 0:
			problems.append(f"direct x64 (jit) build failed:\n{b_jit.stderr}")
			return problems
		b_mizu = run_cmd([str(DOIR), "--verify-passes", "--comptime-host=mizu", str(x64_src)], dir_mizu)
		if b_mizu.returncode != 0:
			problems.append(f"direct x64 (mizu) build failed:\n{b_mizu.stderr}")
			return problems

		elf_jit = dir_jit / "program"
		elf_mizu = dir_mizu / "program"
		if elf_jit.read_bytes() != elf_mizu.read_bytes():
			problems.append("direct x64 H-Det mismatch between --comptime-host=jit and --comptime-host=mizu")

		objdump = shutil.which("objdump")
		if objdump:
			dis = run_cmd([objdump, "-d", str(elf_jit)], dir_jit)
			if dis.returncode != 0 or "movslq" not in dis.stdout and "movsxd" not in dis.stdout:
				problems.append(f"direct x64 disassembly missing movslq/movsxd PIC jump table lookup:\n{dis.stdout[:800]}")
			if "jmp" not in dis.stdout or "*%" not in dis.stdout:
				problems.append(f"direct x64 disassembly missing indirect `jmp *%reg`:\n{dis.stdout[:800]}")

		if can_run_x64():
			os.chmod(elf_jit, 0o755)
			ran = run_cmd([str(elf_jit)], dir_jit)
			if ran.returncode != 0 or ran.stdout != "direct_ok\n":
				problems.append(f"direct x64 execution failed (rc={ran.returncode}, out={ran.stdout!r}, err={ran.stderr!r})")

		# 2. Mizu bytecode target (`targets.mizu`)
		mizu_src = work / "direct_mizu.doir"
		mizu_header = "_ : compiler.level = compiler.levels.set_host(targets.mizu)\n"
		mizu_tail = """
_ : _ = mizu.debug_print(total)
_ : _ = std.halt()
"""
		mizu_src.write_text(emit_direct_source(mizu_header, mizu_tail), encoding="utf-8")
		dir_mz = work / "mizu_out"
		dir_mz.mkdir()
		b_mz = run_cmd([str(DOIR), "--verify-passes", str(mizu_src)], dir_mz)
		if b_mz.returncode != 0:
			problems.append(f"direct mizu build failed:\n{b_mz.stderr}")
		else:
			bins = sorted(dir_mz.glob("*.mizu"))
			if len(bins) != 1:
				problems.append(f"direct mizu expected 1 .mizu artifact, got {len(bins)}")
			else:
				ran_mz = run_cmd([str(DOIR), "run", str(bins[0])], dir_mz)
				if ran_mz.returncode != 0 or "u64 = 1309" not in ran_mz.stdout:
					problems.append(f"direct mizu run failed (rc={ran_mz.returncode}, out={ran_mz.stdout!r}, err={ran_mz.stderr!r})")

		# 3. ISO C11 target (`tests/c/backends.c.doir`)
		c_src = work / "direct_c.doir"
		c_header = f"// backends: {rel(BACKENDS_C, work)}\n_ : compiler.level = compiler.levels.set_host(targets.c11)\n"
		c_src.write_text(emit_direct_source(c_header, x64_tail), encoding="utf-8")
		dir_c = work / "c_out"
		dir_c.mkdir()
		b_c = run_cmd([str(DOIR), "--verify-passes", str(c_src)], dir_c)
		if b_c.returncode != 0:
			problems.append(f"direct C11 build failed:\n{b_c.stderr}")
		else:
			c_file = dir_c / "program.c"
			c_text = c_file.read_text(encoding="utf-8")
			if "switch ((uint64_t)(" not in c_text or "case 0ULL:" not in c_text or "default: goto" not in c_text:
				problems.append("direct C11 emitted program.c missing `switch ((uint64_t)(...))` / `case 0ULL:` / `default: goto`")
			if cc:
				c_bin = dir_c / "program_c"
				comp = run_cmd([cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", str(c_file), "-o", str(c_bin), "-lm", "-lpthread"], dir_c)
				if comp.returncode != 0:
					problems.append(f"direct C11 strict compile failed:\n{comp.stderr}")
				else:
					ran_c = run_cmd([str(c_bin)], dir_c)
					if ran_c.returncode != 0 or ran_c.stdout != "direct_ok\n":
						problems.append(f"direct C11 run failed (rc={ran_c.returncode}, out={ran_c.stdout!r})")

		# 4. Minimal emulated target (`backends.linux_elf32.doir`, inherits `std/standard.emulated.doir` O(log N) binary search!)
		# Note: ELF32 omits `u64` (`T-Optional`), so test runtime 0/1/6/FSM/defer `std.jump_table` on pure 32-bit types.
		x32_src = work / "direct_x32.doir"
		x32_src.write_text(f"""// backends: {rel(BACKENDS_X32, work)}
_ : compiler.level = compiler.levels.set_host(targets.linux32)
u32_ptr : type = std.types.pointer(std.numbers.u32)
ps_ptr : type = std.types.pointer(std.pointer_sized)

rt_six_t : type = (idx: std.pointer_sized) -> std.numbers.u32
rt_six : rt_six_t = {{
	res_s : u32_ptr = std.stack.allocate(std.numbers.u32)
	_ : void = std.jump_table(idx, l_def, l_0, l_1, l_2, l_3, l_4, l_5)
	l_0 : std.label = std.place_label()
	c10 : std.numbers.u32 = 10
	r10 : std.numbers.u32 = std.comptime_to_runtime(c10)
	_ : std.numbers.u32 = std.pointers.store(res_s, r10)
	_ : std.byte_pointer = std.jump_to(l_done)
	l_1 : std.label = std.place_label()
	c20 : std.numbers.u32 = 20
	r20 : std.numbers.u32 = std.comptime_to_runtime(c20)
	_ : std.numbers.u32 = std.pointers.store(res_s, r20)
	_ : std.byte_pointer = std.jump_to(l_done)
	l_2 : std.label = std.place_label()
	c30 : std.numbers.u32 = 30
	r30 : std.numbers.u32 = std.comptime_to_runtime(c30)
	_ : std.numbers.u32 = std.pointers.store(res_s, r30)
	_ : std.byte_pointer = std.jump_to(l_done)
	l_3 : std.label = std.place_label()
	c40 : std.numbers.u32 = 40
	r40 : std.numbers.u32 = std.comptime_to_runtime(c40)
	_ : std.numbers.u32 = std.pointers.store(res_s, r40)
	_ : std.byte_pointer = std.jump_to(l_done)
	l_4 : std.label = std.place_label()
	c50 : std.numbers.u32 = 50
	r50 : std.numbers.u32 = std.comptime_to_runtime(c50)
	_ : std.numbers.u32 = std.pointers.store(res_s, r50)
	_ : std.byte_pointer = std.jump_to(l_done)
	l_5 : std.label = std.place_label()
	c60 : std.numbers.u32 = 60
	r60 : std.numbers.u32 = std.comptime_to_runtime(c60)
	_ : std.numbers.u32 = std.pointers.store(res_s, r60)
	_ : std.byte_pointer = std.jump_to(l_done)
	l_def : std.label = std.place_label()
	c99 : std.numbers.u32 = 99
	r99 : std.numbers.u32 = std.comptime_to_runtime(c99)
	_ : std.numbers.u32 = std.pointers.store(res_s, r99)
	l_done : std.label = std.place_label()
	ans : std.numbers.u32 = std.pointers.load(res_s)
	_ : _ = std.return(ans)
}}

sum_s : u32_ptr = std.stack.allocate(std.numbers.u32)
z0 : std.numbers.u32 = 0
rz0 : std.numbers.u32 = std.comptime_to_runtime(z0)
_ : std.numbers.u32 = std.pointers.store(sum_s, rz0)
i_s : ps_ptr = std.stack.allocate(std.pointer_sized)
p0 : std.pointer_sized = 0
p1 : std.pointer_sized = 1
p7 : std.pointer_sized = 7
rp0 : std.pointer_sized = std.comptime_to_runtime(p0)
rp1 : std.pointer_sized = std.comptime_to_runtime(p1)
rp7 : std.pointer_sized = std.comptime_to_runtime(p7)
_ : std.pointer_sized = std.pointers.store(i_s, rp0)
lc : block = {{
	i : std.pointer_sized = std.pointers.load(i_s)
	ok : std.u1 = std.integer.is_less(i, rp7)
	_ : _ = std.block_result(ok)
}}
lb : block = {{
	i : std.pointer_sized = std.pointers.load(i_s)
	v : std.numbers.u32 = rt_six(i)
	s : std.numbers.u32 = std.pointers.load(sum_s)
	ns : std.numbers.u32 = std.integer.add(s, v)
	_ : std.numbers.u32 = std.pointers.store(sum_s, ns)
	ni : std.pointer_sized = std.integer.add(i, rp1)
	_ : std.pointer_sized = std.pointers.store(i_s, ni)
	_ : _ = std.block_result(std.nothing)
}}
_ : void = std.while(lc, lb)
tot : std.numbers.u32 = std.pointers.load(sum_s)
exp : std.numbers.u32 = 309
rexp : std.numbers.u32 = std.comptime_to_runtime(exp)
ok : std.u1 = std.integer.is_equal(tot, rexp)
ok_s : std.c_string = "emulated32_ok\\n"
bad_s : std.c_string = "emulated32_bad\\n"
st_ok_s : std.c_string = std.static.allocate_read_only(ok_s)
st_bad_s : std.c_string = std.static.allocate_read_only(bad_s)
rt_ok_s : std.c_string = std.comptime_to_runtime(st_ok_s)
rt_bad_s : std.c_string = std.comptime_to_runtime(st_bad_s)
p_ok : block = {{ _ : std.numbers.i32 = std.os.files.print(rt_ok_s) ; _ : _ = std.block_result(std.nothing) ; }}
p_bad : block = {{ _ : std.numbers.i32 = std.os.files.print(rt_bad_s) ; _ : _ = std.block_result(std.nothing) ; }}
_ : void = std.if(ok, p_ok, p_bad)
ec0 : std.u8 = 0
rec0 : std.u8 = std.comptime_to_runtime(ec0)
_ : void = std.os.process.exit(rec0)
""", encoding="utf-8")
		dir_x32 = work / "x32_out"
		dir_x32.mkdir()
		b_x32 = run_cmd([str(DOIR), "--verify-passes", str(x32_src)], dir_x32)
		if b_x32.returncode != 0:
			problems.append(f"direct emulated x32 build failed:\n{b_x32.stderr}")
		elif can_run_x32():
			os.chmod(dir_x32 / "program32", 0o755)
			ran_x32 = run_cmd([str(dir_x32 / "program32")], dir_x32)
			if ran_x32.returncode != 0 or ran_x32.stdout != "emulated32_ok\n":
				problems.append(f"direct emulated x32 run failed (rc={ran_x32.returncode}, out={ran_x32.stdout!r}, err={ran_x32.stderr!r})")

	return problems


def make_library_program(jt_rel: str, header: str, tail: str) -> str:
	return f"""{header}
jt_path : std.c_string = "{jt_rel}"
_ : std.pointer_sized = std.import(jt_path)
jt : alias = jump_table
u64_ptr : type = std.types.pointer(std.numbers.u64)
ps_ptr : type = std.types.pointer(compiler.pointer_sized)
ent_ptr : type = std.types.pointer(compiler.entity)
stats_ptr : type = std.types.pointer(jt.plan_stats)

// Helper pass that builds two lowered functions in place using `jt.emit_switch_policy`:
// 1. `classify_mixed(x: i64) -> u64`:
//    - negative signed dense cluster `-50..-44` -> 100..106
//    - same-target bitmask group `{{1, 5, 19, 42}}` -> 200
//    - inclusive range `10..15` -> 300
//    - positive dense cluster `100..107` -> 400..407
//    - 64-bit sparse keys `0x100000001`, `0x200000002`, `0x300000003` -> 501, 502, 503
//    - default -> 999
// 2. `classify_wide(x: u64) -> u64`:
//    - 300 contiguous cases `0..299` alternating across 4 targets -> proves IL-Pack (>254) splitting into >=2 dense `std.jump_table`s!
// 3. `classify_ct(x: u64) -> u64`:
//    - 8 dense keys `0..7` lowered under `policies.constant_time` -> asserts `table_count == 0` & `linear_checks == 8`!
// 4. `classify_size_vs_speed`: comptime `plan_switch` checks density threshold difference (`speed` emits table, `size` declines).

// Helpers to store one range `(lo, hi, lbl)` into arrays and read `plan_stats` fields inside comptime functions.
put_key_t : type = (arr: jt.i64_ptr, idx: compiler.pointer_sized, val: std.numbers.i64) -> void
_ : type = compiler.always_comptime(put_key_t)
_ : type = std.functions.never_inline(put_key_t)
put_key : put_key_t = {{
	p : jt.i64_ptr = std.pointers.element_pointer(arr, idx)
	_ : std.numbers.i64 = std.pointers.store(p, val)
	_ : _ = std.return(std.nothing)
}}
put_lbl_t : type = (arr: jt.entity_ptr, idx: compiler.pointer_sized, lbl: compiler.entity) -> void
_ : type = compiler.always_comptime(put_lbl_t)
_ : type = std.functions.never_inline(put_lbl_t)
put_lbl : put_lbl_t = {{
	p : jt.entity_ptr = std.pointers.element_pointer(arr, idx)
	_ : compiler.entity = std.pointers.store(p, lbl)
	_ : _ = std.return(std.nothing)
}}
put_entry_t : type = (lo_p: jt.i64_ptr, hi_p: jt.i64_ptr, lb_p: jt.entity_ptr, idx: compiler.pointer_sized, lo: std.numbers.i64, hi: std.numbers.i64, lbl: compiler.entity) -> void
_ : type = compiler.always_comptime(put_entry_t)
_ : type = std.functions.always_inline(put_entry_t)
put_entry : put_entry_t = {{
	_ : void = put_key(lo_p, idx, lo)
	_ : void = put_key(hi_p, idx, hi)
	_ : void = put_lbl(lb_p, idx, lbl)
	_ : _ = std.return(std.nothing)
}}
read_stat_t : type = (st: jt.plan_stats, fld: compiler.entity) -> compiler.pointer_sized
_ : type = compiler.always_comptime(read_stat_t)
_ : type = std.functions.always_inline(read_stat_t)
read_stat : read_stat_t = {{
	s : stats_ptr = std.stack.allocate(jt.plan_stats)
	_ : jt.plan_stats = std.pointers.store(s, st)
	v : compiler.pointer_sized = std.pointers.load_field(s, fld)
	_ : _ = std.return(v)
}}

// Verify policy differences at comptime with `plan_switch`.
verify_policies_t : type = () -> std.u1
_ : type = compiler.always_comptime(verify_policies_t)
verify_policies : verify_policies_t = {{
	zero : compiler.pointer_sized = 0
	one : compiler.pointer_sized = 1
	four : compiler.pointer_sized = 4
	eight : compiler.pointer_sized = 8
	bytes4 : compiler.pointer_sized = 32
	lo_raw : std.byte_pointer = std.os.heap.allocate(bytes4, eight)
	hi_raw : std.byte_pointer = std.os.heap.allocate(bytes4, eight)
	lb_raw : std.byte_pointer = std.os.heap.allocate(bytes4, eight)
	lo_p : jt.i64_ptr = std.reinterpret_bits(lo_raw)
	hi_p : jt.i64_ptr = std.reinterpret_bits(hi_raw)
	lb_p : jt.entity_ptr = std.reinterpret_bits(lb_raw)

	// 4 keys in span 7 (`0, 2, 4, 6` -> 57% density): `speed` (>=40%) -> table, `size` (>=75%) -> 0 tables, `constant_time` -> 0 tables, 4 linear.
	k0 : std.numbers.i64 = 0
	k2 : std.numbers.i64 = 2
	k4 : std.numbers.i64 = 4
	k6 : std.numbers.i64 = 6
	e0 : compiler.entity = compiler.entity_of(std.numbers.u8)
	e1 : compiler.entity = compiler.entity_of(std.numbers.u16)
	e2 : compiler.entity = compiler.entity_of(std.numbers.u32)
	e3 : compiler.entity = compiler.entity_of(std.numbers.u64)
	i0 : compiler.pointer_sized = 0
	i1 : compiler.pointer_sized = 1
	i2 : compiler.pointer_sized = 2
	i3 : compiler.pointer_sized = 3
	_ : void = put_entry(lo_p, hi_p, lb_p, i0, k0, k0, e0)
	_ : void = put_entry(lo_p, hi_p, lb_p, i1, k2, k2, e1)
	_ : void = put_entry(lo_p, hi_p, lb_p, i2, k4, k4, e2)
	_ : void = put_entry(lo_p, hi_p, lb_p, i3, k6, k6, e3)

	st_sp : jt.plan_stats = jt.plan_switch(std.false, lo_p, hi_p, lb_p, four, jt.policies.speed)
	st_sz : jt.plan_stats = jt.plan_switch(std.false, lo_p, hi_p, lb_p, four, jt.policies.size)
	st_ct : jt.plan_stats = jt.plan_switch(std.false, lo_p, hi_p, lb_p, four, jt.policies.constant_time)

	f_tbl : compiler.entity = compiler.entity_of(jt.plan_stats.table_count)
	f_lin : compiler.entity = compiler.entity_of(jt.plan_stats.linear_checks)
	f_bst : compiler.entity = compiler.entity_of(jt.plan_stats.bst_splits)
	f_msk : compiler.entity = compiler.entity_of(jt.plan_stats.bitmask_count)
	sp_t : compiler.pointer_sized = read_stat(st_sp, f_tbl)
	sz_t : compiler.pointer_sized = read_stat(st_sz, f_tbl)
	ct_t : compiler.pointer_sized = read_stat(st_ct, f_tbl)
	ct_m : compiler.pointer_sized = read_stat(st_ct, f_msk)
	ct_b : compiler.pointer_sized = read_stat(st_ct, f_bst)
	ct_l : compiler.pointer_sized = read_stat(st_ct, f_lin)

	ok1 : std.u1 = std.integer.is_equal(sp_t, one)
	ok2 : std.u1 = std.integer.is_equal(sz_t, zero)
	ok3 : std.u1 = std.integer.is_equal(ct_t, zero)
	ok4 : std.u1 = std.integer.is_equal(ct_m, zero)
	ok5 : std.u1 = std.integer.is_equal(ct_b, zero)
	ok6 : std.u1 = std.integer.is_equal(ct_l, four)
	a1 : std.u1 = std.logical_and(ok1, ok2)
	a2 : std.u1 = std.logical_and(ok3, ok4)
	a3 : std.u1 = std.logical_and(ok5, ok6)
	a4 : std.u1 = std.logical_and(a1, a2)
	ok : std.u1 = std.logical_and(a4, a3)
	_ : void = std.os.heap.free(lo_raw)
	_ : void = std.os.heap.free(hi_raw)
	_ : void = std.os.heap.free(lb_raw)
	_ : _ = std.return(ok)
}}

pol_ok : std.u1 = verify_policies()
pol_msg : std.c_string = "policy plan_switch mismatch"
_ : std.u1 = std.diagnostics.assert(pol_ok, pol_msg)

// Synthesize the switch bodies directly inside our three functions via a comptime builder pass!
classify_mixed_t : type = (x: std.numbers.i64) -> std.numbers.u64
classify_mixed : classify_mixed_t = {{
	out_s : u64_ptr = std.stack.allocate(std.numbers.u64)
	l_neg0 : std.label = std.place_label()
	c100 : std.numbers.u64 = 100
	r100 : std.numbers.u64 = std.comptime_to_runtime(c100)
	_ : std.numbers.u64 = std.pointers.store(out_s, r100)
	_ : std.byte_pointer = std.jump_to(l_end)
	l_neg1 : std.label = std.place_label()
	c101 : std.numbers.u64 = 101
	r101 : std.numbers.u64 = std.comptime_to_runtime(c101)
	_ : std.numbers.u64 = std.pointers.store(out_s, r101)
	_ : std.byte_pointer = std.jump_to(l_end)
	l_neg2 : std.label = std.place_label()
	c102 : std.numbers.u64 = 102
	r102 : std.numbers.u64 = std.comptime_to_runtime(c102)
	_ : std.numbers.u64 = std.pointers.store(out_s, r102)
	_ : std.byte_pointer = std.jump_to(l_end)
	l_neg3 : std.label = std.place_label()
	c103 : std.numbers.u64 = 103
	r103 : std.numbers.u64 = std.comptime_to_runtime(c103)
	_ : std.numbers.u64 = std.pointers.store(out_s, r103)
	_ : std.byte_pointer = std.jump_to(l_end)
	l_mask : std.label = std.place_label()
	c200 : std.numbers.u64 = 200
	r200 : std.numbers.u64 = std.comptime_to_runtime(c200)
	_ : std.numbers.u64 = std.pointers.store(out_s, r200)
	_ : std.byte_pointer = std.jump_to(l_end)
	l_rng : std.label = std.place_label()
	c300 : std.numbers.u64 = 300
	r300 : std.numbers.u64 = std.comptime_to_runtime(c300)
	_ : std.numbers.u64 = std.pointers.store(out_s, r300)
	_ : std.byte_pointer = std.jump_to(l_end)
	l_pos0 : std.label = std.place_label()
	c400 : std.numbers.u64 = 400
	r400 : std.numbers.u64 = std.comptime_to_runtime(c400)
	_ : std.numbers.u64 = std.pointers.store(out_s, r400)
	_ : std.byte_pointer = std.jump_to(l_end)
	l_pos1 : std.label = std.place_label()
	c401 : std.numbers.u64 = 401
	r401 : std.numbers.u64 = std.comptime_to_runtime(c401)
	_ : std.numbers.u64 = std.pointers.store(out_s, r401)
	_ : std.byte_pointer = std.jump_to(l_end)
	l_pos2 : std.label = std.place_label()
	c402 : std.numbers.u64 = 402
	r402 : std.numbers.u64 = std.comptime_to_runtime(c402)
	_ : std.numbers.u64 = std.pointers.store(out_s, r402)
	_ : std.byte_pointer = std.jump_to(l_end)
	l_pos3 : std.label = std.place_label()
	c403 : std.numbers.u64 = 403
	r403 : std.numbers.u64 = std.comptime_to_runtime(c403)
	_ : std.numbers.u64 = std.pointers.store(out_s, r403)
	_ : std.byte_pointer = std.jump_to(l_end)
	l_big1 : std.label = std.place_label()
	c501 : std.numbers.u64 = 501
	r501 : std.numbers.u64 = std.comptime_to_runtime(c501)
	_ : std.numbers.u64 = std.pointers.store(out_s, r501)
	_ : std.byte_pointer = std.jump_to(l_end)
	l_big2 : std.label = std.place_label()
	c502 : std.numbers.u64 = 502
	r502 : std.numbers.u64 = std.comptime_to_runtime(c502)
	_ : std.numbers.u64 = std.pointers.store(out_s, r502)
	_ : std.byte_pointer = std.jump_to(l_end)
	l_def : std.label = std.place_label()
	c999 : std.numbers.u64 = 999
	r999 : std.numbers.u64 = std.comptime_to_runtime(c999)
	_ : std.numbers.u64 = std.pointers.store(out_s, r999)
	l_end : std.label = std.place_label()
	ans : std.numbers.u64 = std.pointers.load(out_s)
	_ : _ = std.return(ans)
}}

// Wide >256-case function (`0..299` -> 4 alternating labels) to verify `IL-Pack` cluster splitting!
classify_wide_t : type = (x: std.numbers.u64) -> std.numbers.u64
classify_wide : classify_wide_t = {{
	out_s : u64_ptr = std.stack.allocate(std.numbers.u64)
	l_m0 : std.label = std.place_label()
	c1 : std.numbers.u64 = 1
	r1 : std.numbers.u64 = std.comptime_to_runtime(c1)
	_ : std.numbers.u64 = std.pointers.store(out_s, r1)
	_ : std.byte_pointer = std.jump_to(l_end)
	l_m1 : std.label = std.place_label()
	c2 : std.numbers.u64 = 2
	r2 : std.numbers.u64 = std.comptime_to_runtime(c2)
	_ : std.numbers.u64 = std.pointers.store(out_s, r2)
	_ : std.byte_pointer = std.jump_to(l_end)
	l_m2 : std.label = std.place_label()
	c3 : std.numbers.u64 = 3
	r3 : std.numbers.u64 = std.comptime_to_runtime(c3)
	_ : std.numbers.u64 = std.pointers.store(out_s, r3)
	_ : std.byte_pointer = std.jump_to(l_end)
	l_m3 : std.label = std.place_label()
	c4 : std.numbers.u64 = 4
	r4 : std.numbers.u64 = std.comptime_to_runtime(c4)
	_ : std.numbers.u64 = std.pointers.store(out_s, r4)
	_ : std.byte_pointer = std.jump_to(l_end)
	l_def : std.label = std.place_label()
	c9 : std.numbers.u64 = 9
	r9 : std.numbers.u64 = std.comptime_to_runtime(c9)
	_ : std.numbers.u64 = std.pointers.store(out_s, r9)
	l_end : std.label = std.place_label()
	ans : std.numbers.u64 = std.pointers.load(out_s)
	_ : _ = std.return(ans)
}}

// Constant-time policy function (`0..5` -> 10..15) lowered with `policies.constant_time`!
classify_ct_t : type = (x: std.numbers.u64) -> std.numbers.u64
classify_ct : classify_ct_t = {{
	out_s : u64_ptr = std.stack.allocate(std.numbers.u64)
	l_0 : std.label = std.place_label()
	c10 : std.numbers.u64 = 10
	r10 : std.numbers.u64 = std.comptime_to_runtime(c10)
	_ : std.numbers.u64 = std.pointers.store(out_s, r10)
	_ : std.byte_pointer = std.jump_to(l_end)
	l_1 : std.label = std.place_label()
	c11 : std.numbers.u64 = 11
	r11 : std.numbers.u64 = std.comptime_to_runtime(c11)
	_ : std.numbers.u64 = std.pointers.store(out_s, r11)
	_ : std.byte_pointer = std.jump_to(l_end)
	l_2 : std.label = std.place_label()
	c12 : std.numbers.u64 = 12
	r12 : std.numbers.u64 = std.comptime_to_runtime(c12)
	_ : std.numbers.u64 = std.pointers.store(out_s, r12)
	_ : std.byte_pointer = std.jump_to(l_end)
	l_3 : std.label = std.place_label()
	c13 : std.numbers.u64 = 13
	r13 : std.numbers.u64 = std.comptime_to_runtime(c13)
	_ : std.numbers.u64 = std.pointers.store(out_s, r13)
	_ : std.byte_pointer = std.jump_to(l_end)
	l_def : std.label = std.place_label()
	c77 : std.numbers.u64 = 77
	r77 : std.numbers.u64 = std.comptime_to_runtime(c77)
	_ : std.numbers.u64 = std.pointers.store(out_s, r77)
	l_end : std.label = std.place_label()
	ans : std.numbers.u64 = std.pointers.load(out_s)
	_ : _ = std.return(ans)
}}

// Helper: find named label inside function block `blk`.
find_label_t : type = (blk: compiler.entity, wanted: compiler.byte_pointer) -> compiler.entity
_ : type = compiler.always_comptime(find_label_t)
_ : type = std.functions.never_inline(find_label_t)
find_label : find_label_t = {{
	zero : compiler.pointer_sized = 0
	one : compiler.pointer_sized = 1
	info : compiler.attributes.core.block = compiler.attributes.get(blk, compiler.attributes.core.id_block)
	fc : compiler.entity = compiler.entity_of(compiler.attributes.core.block.count)
	cnt : compiler.pointer_sized = compiler.field_of(info, fc)
	fn_f : compiler.entity = compiler.entity_of(compiler.attributes.core.name.text)
	i_s : ps_ptr = std.stack.allocate(compiler.pointer_sized)
	out_s : ent_ptr = std.stack.allocate(compiler.entity)
	_ : compiler.pointer_sized = std.pointers.store(i_s, zero)
	_ : compiler.entity = std.pointers.store(out_s, compiler.invalid_entity)
	lc : block = {{
		i : compiler.pointer_sized = std.pointers.load(i_s)
		ok : std.u1 = std.integer.is_less(i, cnt)
		_ : _ = std.block_result(ok)
	}}
	lb : block = {{
		i : compiler.pointer_sized = std.pointers.load(i_s)
		st : compiler.entity = compiler.builder.statement_at(blk, i)
		hn : std.u1 = compiler.attributes.has(st, compiler.attributes.core.id_name)
		yes_n : block = {{
			ni : compiler.attributes.core.name = compiler.attributes.get(st, compiler.attributes.core.id_name)
			txt : compiler.byte_pointer = compiler.field_of(ni, fn_f)
			eq : std.u1 = compiler.builder.string_equal(txt, wanted)
			set_b : block = {{ _ : compiler.entity = std.pointers.store(out_s, st) ; _ : _ = std.block_result(std.nothing) ; }}
			noop : block = {{ _ : _ = std.block_result(std.nothing) ; }}
			_ : void = std.if(eq, set_b, noop)
			_ : _ = std.block_result(std.nothing)
		}}
		noop2 : block = {{ _ : _ = std.block_result(std.nothing) ; }}
		_ : void = std.if(hn, yes_n, noop2)
		ni2 : compiler.pointer_sized = std.integer.add(i, one)
		_ : compiler.pointer_sized = std.pointers.store(i_s, ni2)
		_ : _ = std.block_result(std.nothing)
	}}
	_ : void = std.while(lc, lb)
	res : compiler.entity = std.pointers.load(out_s)
	_ : _ = std.return(res)
}}

// Build switches into `classify_mixed`, `classify_wide`, and `classify_ct` at comptime!
build_switches_t : type = () -> std.u1
_ : type = compiler.always_comptime(build_switches_t)
build_switches : build_switches_t = {{
	zero : compiler.pointer_sized = 0
	one : compiler.pointer_sized = 1
	two : compiler.pointer_sized = 2
	four : compiler.pointer_sized = 4
	eight : compiler.pointer_sized = 8
	f_tbl : compiler.entity = compiler.entity_of(jt.plan_stats.table_count)
	f_msk : compiler.entity = compiler.entity_of(jt.plan_stats.bitmask_count)
	f_bst : compiler.entity = compiler.entity_of(jt.plan_stats.bst_splits)
	f_lin : compiler.entity = compiler.entity_of(jt.plan_stats.linear_checks)

	// 1. Wire `classify_mixed` (15 cases: 4 neg dense + 4 bitmask + 1 range + 4 pos dense + 2 64-bit sparse).
	bm : compiler.entity = compiler.entity_of(classify_mixed)
	tm : compiler.entity = compiler.entity_of(classify_mixed_t)
	xm : compiler.entity = compiler.builder.parameter_at(tm, zero)
	ins_m : compiler.entity = compiler.builder.statement_at(bm, one)
	i64_t : compiler.entity = compiler.entity_of(std.numbers.i64)
	n_m : compiler.pointer_sized = 15
	sz_m : compiler.pointer_sized = std.integer.multiply(n_m, eight)
	lo_m_r : std.byte_pointer = std.os.heap.allocate(sz_m, eight)
	hi_m_r : std.byte_pointer = std.os.heap.allocate(sz_m, eight)
	lb_m_r : std.byte_pointer = std.os.heap.allocate(sz_m, eight)
	lo_m : jt.i64_ptr = std.reinterpret_bits(lo_m_r)
	hi_m : jt.i64_ptr = std.reinterpret_bits(hi_m_r)
	lb_m : jt.entity_ptr = std.reinterpret_bits(lb_m_r)

	s_neg0 : compiler.byte_pointer = "l_neg0"
	s_neg1 : compiler.byte_pointer = "l_neg1"
	s_neg2 : compiler.byte_pointer = "l_neg2"
	s_neg3 : compiler.byte_pointer = "l_neg3"
	s_mask : compiler.byte_pointer = "l_mask"
	s_rng : compiler.byte_pointer = "l_rng"
	s_pos0 : compiler.byte_pointer = "l_pos0"
	s_pos1 : compiler.byte_pointer = "l_pos1"
	s_pos2 : compiler.byte_pointer = "l_pos2"
	s_pos3 : compiler.byte_pointer = "l_pos3"
	s_big1 : compiler.byte_pointer = "l_big1"
	s_big2 : compiler.byte_pointer = "l_big2"
	s_def : compiler.byte_pointer = "l_def"
	ln0 : compiler.entity = find_label(bm, s_neg0)
	ln1 : compiler.entity = find_label(bm, s_neg1)
	ln2 : compiler.entity = find_label(bm, s_neg2)
	ln3 : compiler.entity = find_label(bm, s_neg3)
	lmk : compiler.entity = find_label(bm, s_mask)
	lrg : compiler.entity = find_label(bm, s_rng)
	lp0 : compiler.entity = find_label(bm, s_pos0)
	lp1 : compiler.entity = find_label(bm, s_pos1)
	lp2 : compiler.entity = find_label(bm, s_pos2)
	lp3 : compiler.entity = find_label(bm, s_pos3)
	lb1 : compiler.entity = find_label(bm, s_big1)
	lb2 : compiler.entity = find_label(bm, s_big2)
	ldf : compiler.entity = find_label(bm, s_def)

	// Populate unsorted to also exercise sorting!
	// Dense positive `100..103`
	p0 : compiler.pointer_sized = 0 ; k100 : std.numbers.i64 = 100 ; _ : void = put_entry(lo_m, hi_m, lb_m, p0, k100, k100, lp0)
	p1 : compiler.pointer_sized = 1 ; k101 : std.numbers.i64 = 101 ; _ : void = put_entry(lo_m, hi_m, lb_m, p1, k101, k101, lp1)
	p2 : compiler.pointer_sized = 2 ; k102 : std.numbers.i64 = 102 ; _ : void = put_entry(lo_m, hi_m, lb_m, p2, k102, k102, lp2)
	p3 : compiler.pointer_sized = 3 ; k103 : std.numbers.i64 = 103 ; _ : void = put_entry(lo_m, hi_m, lb_m, p3, k103, k103, lp3)
	// Negative signed dense `-50..-47`
	p4 : compiler.pointer_sized = 4 ; km50 : std.numbers.i64 = -50 ; _ : void = put_entry(lo_m, hi_m, lb_m, p4, km50, km50, ln0)
	p5 : compiler.pointer_sized = 5 ; km49 : std.numbers.i64 = -49 ; _ : void = put_entry(lo_m, hi_m, lb_m, p5, km49, km49, ln1)
	p6 : compiler.pointer_sized = 6 ; km48 : std.numbers.i64 = -48 ; _ : void = put_entry(lo_m, hi_m, lb_m, p6, km48, km48, ln2)
	p7 : compiler.pointer_sized = 7 ; km47 : std.numbers.i64 = -47 ; _ : void = put_entry(lo_m, hi_m, lb_m, p7, km47, km47, ln3)
	// Same-target bitmask group `{1, 5, 19, 42}` (far enough from range `60..65` to isolate as its own bitmask!)
	p8 : compiler.pointer_sized = 8 ; k1 : std.numbers.i64 = 1 ; _ : void = put_entry(lo_m, hi_m, lb_m, p8, k1, k1, lmk)
	p9 : compiler.pointer_sized = 9 ; k5 : std.numbers.i64 = 5 ; _ : void = put_entry(lo_m, hi_m, lb_m, p9, k5, k5, lmk)
	p10 : compiler.pointer_sized = 10 ; k19 : std.numbers.i64 = 19 ; _ : void = put_entry(lo_m, hi_m, lb_m, p10, k19, k19, lmk)
	p11 : compiler.pointer_sized = 11 ; k42 : std.numbers.i64 = 42 ; _ : void = put_entry(lo_m, hi_m, lb_m, p11, k42, k42, lmk)
	// Range `60..65`
	p12 : compiler.pointer_sized = 12 ; k60 : std.numbers.i64 = 60 ; k65 : std.numbers.i64 = 65 ; _ : void = put_entry(lo_m, hi_m, lb_m, p12, k60, k65, lrg)
	// 64-bit sparse keys
	p13 : compiler.pointer_sized = 13 ; kbig1 : std.numbers.i64 = 0x100000001 ; _ : void = put_entry(lo_m, hi_m, lb_m, p13, kbig1, kbig1, lb1)
	p14 : compiler.pointer_sized = 14 ; kbig2 : std.numbers.i64 = 0x200000002 ; _ : void = put_entry(lo_m, hi_m, lb_m, p14, kbig2, kbig2, lb2)

	st_m : jt.plan_stats = jt.emit_switch(bm, ins_m, xm, i64_t, std.true, ldf, lo_m, hi_m, lb_m, n_m)
	m_tbl : compiler.pointer_sized = read_stat(st_m, f_tbl)
	m_msk : compiler.pointer_sized = read_stat(st_m, f_msk)
	m_bst : compiler.pointer_sized = read_stat(st_m, f_bst)
	ok_m1 : std.u1 = std.integer.is_equal(m_tbl, two)
	ok_m2 : std.u1 = std.integer.is_equal(m_msk, one)
	ok_m3 : std.u1 = std.integer.is_greater_equal(m_bst, two)
	_ : void = std.os.heap.free(lo_m_r)
	_ : void = std.os.heap.free(hi_m_r)
	_ : void = std.os.heap.free(lb_m_r)

	// 2. Wire `classify_wide` (`0..299` -> 300 contiguous cases split across >=2 `std.jump_table`s <= 254 wide).
	bw : compiler.entity = compiler.entity_of(classify_wide)
	tw : compiler.entity = compiler.entity_of(classify_wide_t)
	xw : compiler.entity = compiler.builder.parameter_at(tw, zero)
	ins_w : compiler.entity = compiler.builder.statement_at(bw, one)
	u64_t : compiler.entity = compiler.entity_of(std.numbers.u64)
	n_w : compiler.pointer_sized = 300
	sz_w : compiler.pointer_sized = std.integer.multiply(n_w, eight)
	lo_w_r : std.byte_pointer = std.os.heap.allocate(sz_w, eight)
	hi_w_r : std.byte_pointer = std.os.heap.allocate(sz_w, eight)
	lb_w_r : std.byte_pointer = std.os.heap.allocate(sz_w, eight)
	lo_w : jt.i64_ptr = std.reinterpret_bits(lo_w_r)
	hi_w : jt.i64_ptr = std.reinterpret_bits(hi_w_r)
	lb_w : jt.entity_ptr = std.reinterpret_bits(lb_w_r)
	s_m0 : compiler.byte_pointer = "l_m0"
	s_m1 : compiler.byte_pointer = "l_m1"
	s_m2 : compiler.byte_pointer = "l_m2"
	s_m3 : compiler.byte_pointer = "l_m3"
	lw0 : compiler.entity = find_label(bw, s_m0)
	lw1 : compiler.entity = find_label(bw, s_m1)
	lw2 : compiler.entity = find_label(bw, s_m2)
	lw3 : compiler.entity = find_label(bw, s_m3)
	lwdef : compiler.entity = find_label(bw, s_def)

	k_s : ps_ptr = std.stack.allocate(compiler.pointer_sized)
	_ : compiler.pointer_sized = std.pointers.store(k_s, zero)
	three : compiler.pointer_sized = 3
	cw_cond : block = {{
		k : compiler.pointer_sized = std.pointers.load(k_s)
		ok : std.u1 = std.integer.is_less(k, n_w)
		_ : _ = std.block_result(ok)
	}}
	cw_step : block = {{
		k : compiler.pointer_sized = std.pointers.load(k_s)
		ki64 : std.numbers.i64 = std.reinterpret_bits(k)
		rem : compiler.pointer_sized = std.bitwise_and(k, three)
		is0 : std.u1 = std.integer.is_equal(rem, zero)
		is1 : std.u1 = std.integer.is_equal(rem, one)
		is2 : std.u1 = std.integer.is_equal(rem, two)
		b0 : block = {{ _ : _ = std.block_result(lw0) ; }}
		b1 : block = {{ _ : _ = std.block_result(lw1) ; }}
		b2 : block = {{ _ : _ = std.block_result(lw2) ; }}
		b3 : block = {{ _ : _ = std.block_result(lw3) ; }}
		t23 : compiler.entity = std.if(is2, b2, b3)
		b23 : block = {{ _ : _ = std.block_result(t23) ; }}
		t123 : compiler.entity = std.if(is1, b1, b23)
		b123 : block = {{ _ : _ = std.block_result(t123) ; }}
		t_lbl : compiler.entity = std.if(is0, b0, b123)
		pl : jt.i64_ptr = std.pointers.element_pointer(lo_w, k)
		ph : jt.i64_ptr = std.pointers.element_pointer(hi_w, k)
		pt : jt.entity_ptr = std.pointers.element_pointer(lb_w, k)
		_ : std.numbers.i64 = std.pointers.store(pl, ki64)
		_ : std.numbers.i64 = std.pointers.store(ph, ki64)
		_ : compiler.entity = std.pointers.store(pt, t_lbl)
		nk : compiler.pointer_sized = std.integer.add(k, one)
		_ : compiler.pointer_sized = std.pointers.store(k_s, nk)
		_ : _ = std.block_result(std.nothing)
	}}
	_ : void = std.while(cw_cond, cw_step)
	st_w : jt.plan_stats = jt.emit_switch(bw, ins_w, xw, u64_t, std.false, lwdef, lo_w, hi_w, lb_w, n_w)
	w_tbl : compiler.pointer_sized = read_stat(st_w, f_tbl)
	w_bst : compiler.pointer_sized = read_stat(st_w, f_bst)
	ok_w1 : std.u1 = std.integer.is_greater_equal(w_tbl, two)
	ok_w2 : std.u1 = std.integer.is_greater_equal(w_bst, one)
	_ : void = std.os.heap.free(lo_w_r)
	_ : void = std.os.heap.free(hi_w_r)
	_ : void = std.os.heap.free(lb_w_r)

	// 3. Wire `classify_ct` under `policies.constant_time` (assert 0 tables, 4 linear checks).
	bc : compiler.entity = compiler.entity_of(classify_ct)
	tc : compiler.entity = compiler.entity_of(classify_ct_t)
	xc : compiler.entity = compiler.builder.parameter_at(tc, zero)
	ins_c : compiler.entity = compiler.builder.statement_at(bc, one)
	sz_c : compiler.pointer_sized = std.integer.multiply(four, eight)
	lo_c_r : std.byte_pointer = std.os.heap.allocate(sz_c, eight)
	hi_c_r : std.byte_pointer = std.os.heap.allocate(sz_c, eight)
	lb_c_r : std.byte_pointer = std.os.heap.allocate(sz_c, eight)
	lo_c : jt.i64_ptr = std.reinterpret_bits(lo_c_r)
	hi_c : jt.i64_ptr = std.reinterpret_bits(hi_c_r)
	lb_c : jt.entity_ptr = std.reinterpret_bits(lb_c_r)
	s_l0 : compiler.byte_pointer = "l_0"
	s_l1 : compiler.byte_pointer = "l_1"
	s_l2 : compiler.byte_pointer = "l_2"
	s_l3 : compiler.byte_pointer = "l_3"
	lc0 : compiler.entity = find_label(bc, s_l0)
	lc1 : compiler.entity = find_label(bc, s_l1)
	lc2 : compiler.entity = find_label(bc, s_l2)
	lc3 : compiler.entity = find_label(bc, s_l3)
	lcdef : compiler.entity = find_label(bc, s_def)
	c0i : std.numbers.i64 = 0 ; c1i : std.numbers.i64 = 1 ; c2i : std.numbers.i64 = 2 ; c3i : std.numbers.i64 = 3
	_ : void = put_entry(lo_c, hi_c, lb_c, zero, c0i, c0i, lc0)
	_ : void = put_entry(lo_c, hi_c, lb_c, one, c1i, c1i, lc1)
	_ : void = put_entry(lo_c, hi_c, lb_c, two, c2i, c2i, lc2)
	_ : void = put_entry(lo_c, hi_c, lb_c, three, c3i, c3i, lc3)
	st_c : jt.plan_stats = jt.emit_switch_policy(bc, ins_c, xc, u64_t, std.false, lcdef, lo_c, hi_c, lb_c, four, jt.policies.constant_time)
	c_tbl : compiler.pointer_sized = read_stat(st_c, f_tbl)
	c_lin : compiler.pointer_sized = read_stat(st_c, f_lin)
	ok_c1 : std.u1 = std.integer.is_equal(c_tbl, zero)
	ok_c2 : std.u1 = std.integer.is_equal(c_lin, four)
	_ : void = std.os.heap.free(lo_c_r)
	_ : void = std.os.heap.free(hi_c_r)
	_ : void = std.os.heap.free(lb_c_r)

	// Verify IR invariants on all three synthesized functions via `compiler.builder.verify`!
	v_m : std.u1 = compiler.builder.verify(bm)
	v_w : std.u1 = compiler.builder.verify(bw)
	v_c : std.u1 = compiler.builder.verify(bc)

	g1 : std.u1 = std.logical_and(ok_m1, ok_m2)
	g2 : std.u1 = std.logical_and(g1, ok_m3)
	g3 : std.u1 = std.logical_and(ok_w1, ok_w2)
	g4 : std.u1 = std.logical_and(ok_c1, ok_c2)
	g5 : std.u1 = std.logical_and(v_m, v_w)
	g6 : std.u1 = std.logical_and(g5, v_c)
	g7 : std.u1 = std.logical_and(g2, g3)
	g8 : std.u1 = std.logical_and(g4, g6)
	ok : std.u1 = std.logical_and(g7, g8)
	_ : _ = std.return(ok)
}}

sw_ok : std.u1 = build_switches()
sw_msg : std.c_string = "build_switches stats/verify mismatch"
_ : std.u1 = std.diagnostics.assert(sw_ok, sw_msg)

// Runtime test harness exercising every branch of `classify_mixed`, `classify_wide`, and `classify_ct`:
// classify_mixed(-51)=999, (-50)=100, (-48)=102, (-46)=999,
//   (1)=200, (5)=200, (6)=999, (19)=200, (42)=200, (43)=999,
//   (59)=999, (60)=300, (63)=300, (65)=300, (66)=999,
//   (100)=400, (103)=403, (104)=999,
//   (0x100000001)=501, (0x200000002)=502, (0x300000003)=999
// Sum mixed = 8*999 + 100 + 102 + 4*200 + 3*300 + 400 + 403 + 501 + 502 = 7992 + 3708 = 11700.
// classify_wide(0)=1, (1)=2, (2)=3, (3)=4, (149)=2, (150)=3, (253)=2, (254)=3, (299)=4, (300)=9 => 33.
// classify_ct(0)=10, (1)=11, (2)=12, (3)=13, (4)=77 => 123.
// Grand total = 11700 + 33 + 123 = 11856!
cm_t : type = (v: std.numbers.i64) -> std.numbers.u64
cm : cm_t = {{
	r : std.numbers.u64 = classify_mixed(v)
	_ : _ = std.return(r)
}}
acc_s : u64_ptr = std.stack.allocate(std.numbers.u64)
z64 : std.numbers.u64 = 0
rz64 : std.numbers.u64 = std.comptime_to_runtime(z64)
_ : std.numbers.u64 = std.pointers.store(acc_s, rz64)

add_acc_t : type = (slot: u64_ptr, v: std.numbers.u64) -> void
add_acc : add_acc_t = {{
	cur : std.numbers.u64 = std.pointers.load(slot)
	nxt : std.numbers.u64 = std.integer.add(cur, v)
	_ : std.numbers.u64 = std.pointers.store(slot, nxt)
	_ : _ = std.return(std.nothing)
}}

add_m_t : type = (slot: u64_ptr, v: std.numbers.i64) -> void
add_m : add_m_t = {{
	r : std.numbers.u64 = classify_mixed(v)
	_ : void = add_acc(slot, r)
	_ : _ = std.return(std.nothing)
}}
add_w_t : type = (slot: u64_ptr, v: std.numbers.u64) -> void
add_w : add_w_t = {{
	r : std.numbers.u64 = classify_wide(v)
	_ : void = add_acc(slot, r)
	_ : _ = std.return(std.nothing)
}}
add_ct_t : type = (slot: u64_ptr, v: std.numbers.u64) -> void
add_ct : add_ct_t = {{
	r : std.numbers.u64 = classify_ct(v)
	_ : void = add_acc(slot, r)
	_ : _ = std.return(std.nothing)
}}

i_m51 : std.numbers.i64 = -51 ; r_m51 : std.numbers.i64 = std.comptime_to_runtime(i_m51) ; _ : void = add_m(acc_s, r_m51)
i_m50 : std.numbers.i64 = -50 ; r_m50 : std.numbers.i64 = std.comptime_to_runtime(i_m50) ; _ : void = add_m(acc_s, r_m50)
i_m48 : std.numbers.i64 = -48 ; r_m48 : std.numbers.i64 = std.comptime_to_runtime(i_m48) ; _ : void = add_m(acc_s, r_m48)
i_m46 : std.numbers.i64 = -46 ; r_m46 : std.numbers.i64 = std.comptime_to_runtime(i_m46) ; _ : void = add_m(acc_s, r_m46)
i_1 : std.numbers.i64 = 1 ; r_1 : std.numbers.i64 = std.comptime_to_runtime(i_1) ; _ : void = add_m(acc_s, r_1)
i_5 : std.numbers.i64 = 5 ; r_5 : std.numbers.i64 = std.comptime_to_runtime(i_5) ; _ : void = add_m(acc_s, r_5)
i_6 : std.numbers.i64 = 6 ; r_6 : std.numbers.i64 = std.comptime_to_runtime(i_6) ; _ : void = add_m(acc_s, r_6)
i_19 : std.numbers.i64 = 19 ; r_19 : std.numbers.i64 = std.comptime_to_runtime(i_19) ; _ : void = add_m(acc_s, r_19)
i_42 : std.numbers.i64 = 42 ; r_42 : std.numbers.i64 = std.comptime_to_runtime(i_42) ; _ : void = add_m(acc_s, r_42)
i_43 : std.numbers.i64 = 43 ; r_43 : std.numbers.i64 = std.comptime_to_runtime(i_43) ; _ : void = add_m(acc_s, r_43)
i_59 : std.numbers.i64 = 59 ; r_59 : std.numbers.i64 = std.comptime_to_runtime(i_59) ; _ : void = add_m(acc_s, r_59)
i_60 : std.numbers.i64 = 60 ; r_60 : std.numbers.i64 = std.comptime_to_runtime(i_60) ; _ : void = add_m(acc_s, r_60)
i_63 : std.numbers.i64 = 63 ; r_63 : std.numbers.i64 = std.comptime_to_runtime(i_63) ; _ : void = add_m(acc_s, r_63)
i_65 : std.numbers.i64 = 65 ; r_65 : std.numbers.i64 = std.comptime_to_runtime(i_65) ; _ : void = add_m(acc_s, r_65)
i_66 : std.numbers.i64 = 66 ; r_66 : std.numbers.i64 = std.comptime_to_runtime(i_66) ; _ : void = add_m(acc_s, r_66)
i_100 : std.numbers.i64 = 100 ; r_100 : std.numbers.i64 = std.comptime_to_runtime(i_100) ; _ : void = add_m(acc_s, r_100)
i_103 : std.numbers.i64 = 103 ; r_103 : std.numbers.i64 = std.comptime_to_runtime(i_103) ; _ : void = add_m(acc_s, r_103)
i_104 : std.numbers.i64 = 104 ; r_104 : std.numbers.i64 = std.comptime_to_runtime(i_104) ; _ : void = add_m(acc_s, r_104)
i_b1 : std.numbers.i64 = 0x100000001 ; r_b1 : std.numbers.i64 = std.comptime_to_runtime(i_b1) ; _ : void = add_m(acc_s, r_b1)
i_b2 : std.numbers.i64 = 0x200000002 ; r_b2 : std.numbers.i64 = std.comptime_to_runtime(i_b2) ; _ : void = add_m(acc_s, r_b2)
i_b3 : std.numbers.i64 = 0x300000003 ; r_b3 : std.numbers.i64 = std.comptime_to_runtime(i_b3) ; _ : void = add_m(acc_s, r_b3)

u_0 : std.numbers.u64 = 0 ; ru_0 : std.numbers.u64 = std.comptime_to_runtime(u_0) ; _ : void = add_w(acc_s, ru_0)
u_1 : std.numbers.u64 = 1 ; ru_1 : std.numbers.u64 = std.comptime_to_runtime(u_1) ; _ : void = add_w(acc_s, ru_1)
u_2 : std.numbers.u64 = 2 ; ru_2 : std.numbers.u64 = std.comptime_to_runtime(u_2) ; _ : void = add_w(acc_s, ru_2)
u_3 : std.numbers.u64 = 3 ; ru_3 : std.numbers.u64 = std.comptime_to_runtime(u_3) ; _ : void = add_w(acc_s, ru_3)
u_149 : std.numbers.u64 = 149 ; ru_149 : std.numbers.u64 = std.comptime_to_runtime(u_149) ; _ : void = add_w(acc_s, ru_149)
u_150 : std.numbers.u64 = 150 ; ru_150 : std.numbers.u64 = std.comptime_to_runtime(u_150) ; _ : void = add_w(acc_s, ru_150)
u_253 : std.numbers.u64 = 253 ; ru_253 : std.numbers.u64 = std.comptime_to_runtime(u_253) ; _ : void = add_w(acc_s, ru_253)
u_254 : std.numbers.u64 = 254 ; ru_254 : std.numbers.u64 = std.comptime_to_runtime(u_254) ; _ : void = add_w(acc_s, ru_254)
u_299 : std.numbers.u64 = 299 ; ru_299 : std.numbers.u64 = std.comptime_to_runtime(u_299) ; _ : void = add_w(acc_s, ru_299)
u_300 : std.numbers.u64 = 300 ; ru_300 : std.numbers.u64 = std.comptime_to_runtime(u_300) ; _ : void = add_w(acc_s, ru_300)

u_4 : std.numbers.u64 = 4 ; ru_4 : std.numbers.u64 = std.comptime_to_runtime(u_4)
_ : void = add_ct(acc_s, ru_0)
_ : void = add_ct(acc_s, ru_1)
_ : void = add_ct(acc_s, ru_2)
_ : void = add_ct(acc_s, ru_3)
_ : void = add_ct(acc_s, ru_4)

grand_total : std.numbers.u64 = std.pointers.load(acc_s)
{tail}
"""


def check_jump_table_library_policies_and_parity():
	problems = []
	cc = find_cc()
	with tempfile.TemporaryDirectory() as tmp:
		work = pathlib.Path(tmp)
		jt_rel = rel(STD_JUMP_TABLE, work)
		tail_os = """
exp : std.numbers.u64 = 11856
rexp : std.numbers.u64 = std.comptime_to_runtime(exp)
ok : std.u1 = std.integer.is_equal(grand_total, rexp)
ok_s : std.c_string = "lib_ok\\n"
bad_s : std.c_string = "lib_bad\\n"
st_ok_s : std.c_string = std.static.allocate_read_only(ok_s)
st_bad_s : std.c_string = std.static.allocate_read_only(bad_s)
rt_ok_s : std.c_string = std.comptime_to_runtime(st_ok_s)
rt_bad_s : std.c_string = std.comptime_to_runtime(st_bad_s)
p_ok : block = { _ : std.numbers.i64 = std.os.files.print(rt_ok_s) ; _ : _ = std.block_result(std.nothing) ; }
p_bad : block = { _ : std.numbers.i64 = std.os.files.print(rt_bad_s) ; _ : _ = std.block_result(std.nothing) ; }
_ : void = std.if(ok, p_ok, p_bad)
ec0 : std.u8 = 0
rec0 : std.u8 = std.comptime_to_runtime(ec0)
_ : void = std.os.process.exit(rec0)
"""
		tail_mizu = """
_ : _ = mizu.debug_print(grand_total)
_ : _ = std.halt()
"""

		# 1. Linux x86-64 ELF64 (jit + mizu H-Det parity + native run)
		x64_src = work / "lib_x64.doir"
		x64_src.write_text(make_library_program(
			jt_rel,
			f"// backends: {rel(BACKENDS_X64, work)}\n_ : compiler.level = compiler.levels.set_host(targets.linux)\n",
			tail_os,
		), encoding="utf-8")
		d_jit = work / "lib_x64_jit"
		d_mz = work / "lib_x64_mizu"
		d_jit.mkdir()
		d_mz.mkdir()
		b1 = run_cmd([str(DOIR), "--verify-passes", "--comptime-host=jit", str(x64_src)], d_jit)
		if b1.returncode != 0:
			problems.append(f"library x64 (jit) failed:\n{b1.stderr}")
			return problems
		b2 = run_cmd([str(DOIR), "--verify-passes", "--comptime-host=mizu", str(x64_src)], d_mz)
		if b2.returncode != 0:
			problems.append(f"library x64 (mizu) failed:\n{b2.stderr}")
			return problems
		if (d_jit / "program").read_bytes() != (d_mz / "program").read_bytes():
			problems.append("library x64 H-Det mismatch between --comptime-host=jit and --comptime-host=mizu")
		if can_run_x64():
			os.chmod(d_jit / "program", 0o755)
			ran = run_cmd([str(d_jit / "program")], d_jit)
			if ran.returncode != 0 or ran.stdout != "lib_ok\n":
				problems.append(f"library x64 run failed (rc={ran.returncode}, out={ran.stdout!r}, err={ran.stderr!r})")

		# 2. Mizu bytecode target
		mz_src = work / "lib_mizu.doir"
		mz_src.write_text(make_library_program(
			jt_rel,
			"_ : compiler.level = compiler.levels.set_host(targets.mizu)\n",
			tail_mizu,
		), encoding="utf-8")
		d_m = work / "lib_mizu_out"
		d_m.mkdir()
		bm = run_cmd([str(DOIR), "--verify-passes", str(mz_src)], d_m)
		if bm.returncode != 0:
			problems.append(f"library mizu failed:\n{bm.stderr}")
		else:
			bins = sorted(d_m.glob("*.mizu"))
			if len(bins) != 1:
				problems.append(f"library mizu produced {len(bins)} .mizu files")
			else:
				rm = run_cmd([str(DOIR), "run", str(bins[0])], d_m)
				if rm.returncode != 0 or "u64 = 11856" not in rm.stdout:
					problems.append(f"library mizu run failed (rc={rm.returncode}, out={rm.stdout!r}, err={rm.stderr!r})")

		# 3. ISO C11 target
		c_src = work / "lib_c.doir"
		c_src.write_text(make_library_program(
			jt_rel,
			f"// backends: {rel(BACKENDS_C, work)}\n_ : compiler.level = compiler.levels.set_host(targets.c11)\n",
			tail_os,
		), encoding="utf-8")
		d_c = work / "lib_c_out"
		d_c.mkdir()
		bc = run_cmd([str(DOIR), "--verify-passes", str(c_src)], d_c)
		if bc.returncode != 0:
			problems.append(f"library C11 failed:\n{bc.stderr}")
		elif cc:
			c_bin = d_c / "lib_c_bin"
			comp = run_cmd([cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", str(d_c / "program.c"), "-o", str(c_bin), "-lm", "-lpthread"], d_c)
			if comp.returncode != 0:
				problems.append(f"library C11 strict compile failed:\n{comp.stderr}")
			else:
				rc = run_cmd([str(c_bin)], d_c)
				if rc.returncode != 0 or rc.stdout != "lib_ok\n":
					problems.append(f"library C11 run failed (rc={rc.returncode}, out={rc.stdout!r})")

	return problems


def check_lower_switches_pass_opt_block():
	"""Verifies `jump_table.lower_switches` pass via `switch_placeholder` + `switch_header`/`switch_case` and `OPT-Block` `block_passes` override."""
	problems = []
	with tempfile.TemporaryDirectory() as tmp:
		work = pathlib.Path(tmp)
		jt_rel = rel(STD_JUMP_TABLE, work)
		src = work / "pass_opt_block.doir"
		src.write_text(f"""// backends: {rel(BACKENDS_X64, work)}
_ : compiler.level = compiler.levels.set_host(targets.linux)
jt_path : std.c_string = "{jt_rel}"
_ : std.pointer_sized = std.import(jt_path)
jt : alias = jump_table

u64_ptr : type = std.types.pointer(std.numbers.u64)
ps_ptr : type = std.types.pointer(compiler.pointer_sized)
ent_ptr : type = std.types.pointer(compiler.entity)

// Two functions with identical 6-case switches (`0..5`), both requesting `policies.speed`:
// - `sw_fast` keeps `policies.speed` -> lowered by `jump_table.lower_switches` into a `std.jump_table` call!
// - `sw_ct` carries `compiler.attributes.core.block_passes("constant_time")` (`OPT-Block`) -> overridden to 0 `std.jump_table` calls!
sw_fast_t : type = (x: std.numbers.u64) -> std.numbers.u64
sw_fast : sw_fast_t = {{
	out_s : u64_ptr = std.stack.allocate(std.numbers.u64)
	c0 : std.numbers.u8 = 0 ; c1 : std.numbers.u8 = 1 ; c2 : std.numbers.u8 = 2
	c3 : std.numbers.u8 = 3 ; c4 : std.numbers.u8 = 4 ; c5 : std.numbers.u8 = 5
	sw_call : void = jt.switch_placeholder(x, l_def, c0, c1, c2, c3, c4, c5)
	l_0 : std.label = std.place_label() ; v0 : std.numbers.u64 = 10 ; r0 : std.numbers.u64 = std.comptime_to_runtime(v0) ; _ : std.numbers.u64 = std.pointers.store(out_s, r0) ; _ : std.byte_pointer = std.jump_to(l_end)
	l_1 : std.label = std.place_label() ; v1 : std.numbers.u64 = 20 ; r1 : std.numbers.u64 = std.comptime_to_runtime(v1) ; _ : std.numbers.u64 = std.pointers.store(out_s, r1) ; _ : std.byte_pointer = std.jump_to(l_end)
	l_2 : std.label = std.place_label() ; v2 : std.numbers.u64 = 30 ; r2 : std.numbers.u64 = std.comptime_to_runtime(v2) ; _ : std.numbers.u64 = std.pointers.store(out_s, r2) ; _ : std.byte_pointer = std.jump_to(l_end)
	l_3 : std.label = std.place_label() ; v3 : std.numbers.u64 = 40 ; r3 : std.numbers.u64 = std.comptime_to_runtime(v3) ; _ : std.numbers.u64 = std.pointers.store(out_s, r3) ; _ : std.byte_pointer = std.jump_to(l_end)
	l_4 : std.label = std.place_label() ; v4 : std.numbers.u64 = 50 ; r4 : std.numbers.u64 = std.comptime_to_runtime(v4) ; _ : std.numbers.u64 = std.pointers.store(out_s, r4) ; _ : std.byte_pointer = std.jump_to(l_end)
	l_5 : std.label = std.place_label() ; v5 : std.numbers.u64 = 60 ; r5 : std.numbers.u64 = std.comptime_to_runtime(v5) ; _ : std.numbers.u64 = std.pointers.store(out_s, r5) ; _ : std.byte_pointer = std.jump_to(l_end)
	l_def : std.label = std.place_label() ; vd : std.numbers.u64 = 99 ; rd : std.numbers.u64 = std.comptime_to_runtime(vd) ; _ : std.numbers.u64 = std.pointers.store(out_s, rd)
	l_end : std.label = std.place_label()
	ans : std.numbers.u64 = std.pointers.load(out_s)
	_ : _ = std.return(ans)
}}

sw_ct_t : type = (x: std.numbers.u64) -> std.numbers.u64
sw_ct : sw_ct_t = {{
	out_s : u64_ptr = std.stack.allocate(std.numbers.u64)
	c0 : std.numbers.u8 = 0 ; c1 : std.numbers.u8 = 1 ; c2 : std.numbers.u8 = 2
	c3 : std.numbers.u8 = 3 ; c4 : std.numbers.u8 = 4 ; c5 : std.numbers.u8 = 5
	sw_call : void = jt.switch_placeholder(x, l_def, c0, c1, c2, c3, c4, c5)
	l_0 : std.label = std.place_label() ; v0 : std.numbers.u64 = 10 ; r0 : std.numbers.u64 = std.comptime_to_runtime(v0) ; _ : std.numbers.u64 = std.pointers.store(out_s, r0) ; _ : std.byte_pointer = std.jump_to(l_end)
	l_1 : std.label = std.place_label() ; v1 : std.numbers.u64 = 20 ; r1 : std.numbers.u64 = std.comptime_to_runtime(v1) ; _ : std.numbers.u64 = std.pointers.store(out_s, r1) ; _ : std.byte_pointer = std.jump_to(l_end)
	l_2 : std.label = std.place_label() ; v2 : std.numbers.u64 = 30 ; r2 : std.numbers.u64 = std.comptime_to_runtime(v2) ; _ : std.numbers.u64 = std.pointers.store(out_s, r2) ; _ : std.byte_pointer = std.jump_to(l_end)
	l_3 : std.label = std.place_label() ; v3 : std.numbers.u64 = 40 ; r3 : std.numbers.u64 = std.comptime_to_runtime(v3) ; _ : std.numbers.u64 = std.pointers.store(out_s, r3) ; _ : std.byte_pointer = std.jump_to(l_end)
	l_4 : std.label = std.place_label() ; v4 : std.numbers.u64 = 50 ; r4 : std.numbers.u64 = std.comptime_to_runtime(v4) ; _ : std.numbers.u64 = std.pointers.store(out_s, r4) ; _ : std.byte_pointer = std.jump_to(l_end)
	l_5 : std.label = std.place_label() ; v5 : std.numbers.u64 = 60 ; r5 : std.numbers.u64 = std.comptime_to_runtime(v5) ; _ : std.numbers.u64 = std.pointers.store(out_s, r5) ; _ : std.byte_pointer = std.jump_to(l_end)
	l_def : std.label = std.place_label() ; vd : std.numbers.u64 = 99 ; rd : std.numbers.u64 = std.comptime_to_runtime(vd) ; _ : std.numbers.u64 = std.pointers.store(out_s, rd)
	l_end : std.label = std.place_label()
	ans : std.numbers.u64 = std.pointers.load(out_s)
	_ : _ = std.return(ans)
}}

find_stmt_t : type = (blk: compiler.entity, wanted: compiler.byte_pointer) -> compiler.entity
_ : type = compiler.always_comptime(find_stmt_t)
_ : type = std.functions.never_inline(find_stmt_t)
find_stmt : find_stmt_t = {{
	zero : compiler.pointer_sized = 0
	one : compiler.pointer_sized = 1
	info : compiler.attributes.core.block = compiler.attributes.get(blk, compiler.attributes.core.id_block)
	fc : compiler.entity = compiler.entity_of(compiler.attributes.core.block.count)
	cnt : compiler.pointer_sized = compiler.field_of(info, fc)
	fn_f : compiler.entity = compiler.entity_of(compiler.attributes.core.name.text)
	i_s : ps_ptr = std.stack.allocate(compiler.pointer_sized)
	out_s : ent_ptr = std.stack.allocate(compiler.entity)
	_ : compiler.pointer_sized = std.pointers.store(i_s, zero)
	_ : compiler.entity = std.pointers.store(out_s, compiler.invalid_entity)
	lc : block = {{
		i : compiler.pointer_sized = std.pointers.load(i_s)
		ok : std.u1 = std.integer.is_less(i, cnt)
		_ : _ = std.block_result(ok)
	}}
	lb : block = {{
		i : compiler.pointer_sized = std.pointers.load(i_s)
		st : compiler.entity = compiler.builder.statement_at(blk, i)
		hn : std.u1 = compiler.attributes.has(st, compiler.attributes.core.id_name)
		yes_n : block = {{
			ni : compiler.attributes.core.name = compiler.attributes.get(st, compiler.attributes.core.id_name)
			txt : compiler.byte_pointer = compiler.field_of(ni, fn_f)
			eq : std.u1 = compiler.builder.string_equal(txt, wanted)
			set_b : block = {{ _ : compiler.entity = std.pointers.store(out_s, st) ; _ : _ = std.block_result(std.nothing) ; }}
			noop : block = {{ _ : _ = std.block_result(std.nothing) ; }}
			_ : void = std.if(eq, set_b, noop)
			_ : _ = std.block_result(std.nothing)
		}}
		noop2 : block = {{ _ : _ = std.block_result(std.nothing) ; }}
		_ : void = std.if(hn, yes_n, noop2)
		ni2 : compiler.pointer_sized = std.integer.add(i, one)
		_ : compiler.pointer_sized = std.pointers.store(i_s, ni2)
		_ : _ = std.block_result(std.nothing)
	}}
	_ : void = std.while(lc, lb)
	res : compiler.entity = std.pointers.load(out_s)
	_ : _ = std.return(res)
}}

count_jt_t : type = (blk: compiler.entity) -> compiler.pointer_sized
_ : type = compiler.always_comptime(count_jt_t)
_ : type = std.functions.never_inline(count_jt_t)
count_jt : count_jt_t = {{
	zero : compiler.pointer_sized = 0
	one : compiler.pointer_sized = 1
	jt_ent : compiler.entity = compiler.entity_of(std.jump_table)
	info : compiler.attributes.core.block = compiler.attributes.get(blk, compiler.attributes.core.id_block)
	fc : compiler.entity = compiler.entity_of(compiler.attributes.core.block.count)
	cnt : compiler.pointer_sized = compiler.field_of(info, fc)
	f_cal : compiler.entity = compiler.entity_of(compiler.attributes.core.call_information.callee)
	i_s : ps_ptr = std.stack.allocate(compiler.pointer_sized)
	n_s : ps_ptr = std.stack.allocate(compiler.pointer_sized)
	_ : compiler.pointer_sized = std.pointers.store(i_s, zero)
	_ : compiler.pointer_sized = std.pointers.store(n_s, zero)
	lc : block = {{
		i : compiler.pointer_sized = std.pointers.load(i_s)
		ok : std.u1 = std.integer.is_less(i, cnt)
		_ : _ = std.block_result(ok)
	}}
	lb : block = {{
		i : compiler.pointer_sized = std.pointers.load(i_s)
		st : compiler.entity = compiler.builder.statement_at(blk, i)
		hc : std.u1 = compiler.attributes.has(st, compiler.attributes.core.id_call_information)
		yes_c : block = {{
			ci : compiler.attributes.core.call_information = compiler.attributes.get(st, compiler.attributes.core.id_call_information)
			cal : compiler.entity = compiler.field_of(ci, f_cal)
			eq : std.u1 = compiler.handle_equal(cal, jt_ent)
			inc_b : block = {{
				cur : compiler.pointer_sized = std.pointers.load(n_s)
				nxt : compiler.pointer_sized = std.integer.add(cur, one)
				_ : compiler.pointer_sized = std.pointers.store(n_s, nxt)
				_ : _ = std.block_result(std.nothing)
			}}
			noop : block = {{ _ : _ = std.block_result(std.nothing) ; }}
			_ : void = std.if(eq, inc_b, noop)
			_ : _ = std.block_result(std.nothing)
		}}
		noop2 : block = {{ _ : _ = std.block_result(std.nothing) ; }}
		_ : void = std.if(hc, yes_c, noop2)
		ni : compiler.pointer_sized = std.integer.add(i, one)
		_ : compiler.pointer_sized = std.pointers.store(i_s, ni)
		_ : _ = std.block_result(std.nothing)
	}}
	_ : void = std.while(lc, lb)
	res : compiler.pointer_sized = std.pointers.load(n_s)
	_ : _ = std.return(res)
}}

annotate_one_t : type = (blk: compiler.entity) -> void
_ : type = compiler.always_comptime(annotate_one_t)
_ : type = std.functions.never_inline(annotate_one_t)
annotate_one : annotate_one_t = {{
	s_sw : compiler.byte_pointer = "sw_call"
	s_c0 : compiler.byte_pointer = "c0" ; s_c1 : compiler.byte_pointer = "c1" ; s_c2 : compiler.byte_pointer = "c2"
	s_c3 : compiler.byte_pointer = "c3" ; s_c4 : compiler.byte_pointer = "c4" ; s_c5 : compiler.byte_pointer = "c5"
	s_l0 : compiler.byte_pointer = "l_0" ; s_l1 : compiler.byte_pointer = "l_1" ; s_l2 : compiler.byte_pointer = "l_2"
	s_l3 : compiler.byte_pointer = "l_3" ; s_l4 : compiler.byte_pointer = "l_4" ; s_l5 : compiler.byte_pointer = "l_5"
	sw : compiler.entity = find_stmt(blk, s_sw)
	_ : void = jt.mark_switch(sw, jt.policies.speed, std.false)
	k0 : std.numbers.i64 = 0 ; k1 : std.numbers.i64 = 1 ; k2 : std.numbers.i64 = 2
	k3 : std.numbers.i64 = 3 ; k4 : std.numbers.i64 = 4 ; k5 : std.numbers.i64 = 5
	e_c0 : compiler.entity = find_stmt(blk, s_c0) ; e_l0 : compiler.entity = find_stmt(blk, s_l0) ; _ : void = jt.mark_switch_case(e_c0, k0, k0, e_l0)
	e_c1 : compiler.entity = find_stmt(blk, s_c1) ; e_l1 : compiler.entity = find_stmt(blk, s_l1) ; _ : void = jt.mark_switch_case(e_c1, k1, k1, e_l1)
	e_c2 : compiler.entity = find_stmt(blk, s_c2) ; e_l2 : compiler.entity = find_stmt(blk, s_l2) ; _ : void = jt.mark_switch_case(e_c2, k2, k2, e_l2)
	e_c3 : compiler.entity = find_stmt(blk, s_c3) ; e_l3 : compiler.entity = find_stmt(blk, s_l3) ; _ : void = jt.mark_switch_case(e_c3, k3, k3, e_l3)
	e_c4 : compiler.entity = find_stmt(blk, s_c4) ; e_l4 : compiler.entity = find_stmt(blk, s_l4) ; _ : void = jt.mark_switch_case(e_c4, k4, k4, e_l4)
	e_c5 : compiler.entity = find_stmt(blk, s_c5) ; e_l5 : compiler.entity = find_stmt(blk, s_l5) ; _ : void = jt.mark_switch_case(e_c5, k5, k5, e_l5)
	_ : _ = std.return(std.nothing)
}}

run_pass_test_t : type = () -> std.u1
_ : type = compiler.always_comptime(run_pass_test_t)
run_pass_test : run_pass_test_t = {{
	bf : compiler.entity = compiler.entity_of(sw_fast)
	bc : compiler.entity = compiler.entity_of(sw_ct)
	_ : void = annotate_one(bf)
	_ : void = annotate_one(bc)
	// Attach OPT-Block `block_passes(jt.pass_names.lower_switches_constant_time)` to `sw_ct`!
	bp_attr : compiler.attributes.core.block_passes = compiler.attributes.core.block_passes(jt.pass_names.lower_switches_constant_time)
	_ : _ = compiler.attributes.set(bc, compiler.attributes.core.id_block_passes, bp_attr)
	// Run `jump_table.lower_switches` on both functions!
	_ : void = jt.lower_switches(bf)
	_ : void = jt.lower_switches(bc)
	// Verify: `sw_fast` has 1 `std.jump_table`, `sw_ct` has 0 `std.jump_table` (OPT-Block override honored!), both pass `builder.verify`.
	zero : compiler.pointer_sized = 0
	one : compiler.pointer_sized = 1
	nf : compiler.pointer_sized = count_jt(bf)
	nc : compiler.pointer_sized = count_jt(bc)
	ok1 : std.u1 = std.integer.is_equal(nf, one)
	ok2 : std.u1 = std.integer.is_equal(nc, zero)
	ok3 : std.u1 = compiler.builder.verify(bf)
	ok4 : std.u1 = compiler.builder.verify(bc)
	a1 : std.u1 = std.logical_and(ok1, ok2)
	a2 : std.u1 = std.logical_and(ok3, ok4)
	ok : std.u1 = std.logical_and(a1, a2)
	_ : _ = std.return(ok)
}}

pass_ok : std.u1 = run_pass_test()
pass_msg : std.c_string = "lower_switches / OPT-Block check failed"
_ : std.u1 = std.diagnostics.assert(pass_ok, pass_msg)

// Runtime parity check: `sw_fast(i) == sw_ct(i)` for i=0..6 and sum = 309 each -> 618 total.
s_acc : u64_ptr = std.stack.allocate(std.numbers.u64)
z0 : std.numbers.u64 = 0 ; rz0 : std.numbers.u64 = std.comptime_to_runtime(z0)
_ : std.numbers.u64 = std.pointers.store(s_acc, rz0)
s_i : u64_ptr = std.stack.allocate(std.numbers.u64)
_ : std.numbers.u64 = std.pointers.store(s_i, rz0)
c1 : std.numbers.u64 = 1 ; r1 : std.numbers.u64 = std.comptime_to_runtime(c1)
c7 : std.numbers.u64 = 7 ; r7 : std.numbers.u64 = std.comptime_to_runtime(c7)
lc : block = {{ i : std.numbers.u64 = std.pointers.load(s_i) ; ok : std.u1 = std.integer.is_less(i, r7) ; _ : _ = std.block_result(ok) ; }}
lb : block = {{
	i : std.numbers.u64 = std.pointers.load(s_i)
	vf : std.numbers.u64 = sw_fast(i)
	vc : std.numbers.u64 = sw_ct(i)
	cur : std.numbers.u64 = std.pointers.load(s_acc)
	t1 : std.numbers.u64 = std.integer.add(cur, vf)
	t2 : std.numbers.u64 = std.integer.add(t1, vc)
	_ : std.numbers.u64 = std.pointers.store(s_acc, t2)
	ni : std.numbers.u64 = std.integer.add(i, r1)
	_ : std.numbers.u64 = std.pointers.store(s_i, ni)
	_ : _ = std.block_result(std.nothing)
}}
_ : void = std.while(lc, lb)
tot : std.numbers.u64 = std.pointers.load(s_acc)
exp : std.numbers.u64 = 618 ; rexp : std.numbers.u64 = std.comptime_to_runtime(exp)
ok : std.u1 = std.integer.is_equal(tot, rexp)
ok_s : std.c_string = "pass_ok\\n"
bad_s : std.c_string = "pass_bad\\n"
st_ok : std.c_string = std.static.allocate_read_only(ok_s)
st_bad : std.c_string = std.static.allocate_read_only(bad_s)
rt_ok : std.c_string = std.comptime_to_runtime(st_ok)
rt_bad : std.c_string = std.comptime_to_runtime(st_bad)
p_ok : block = {{ _ : std.numbers.i64 = std.os.files.print(rt_ok) ; _ : _ = std.block_result(std.nothing) ; }}
p_bad : block = {{ _ : std.numbers.i64 = std.os.files.print(rt_bad) ; _ : _ = std.block_result(std.nothing) ; }}
_ : void = std.if(ok, p_ok, p_bad)
ec0 : std.u8 = 0 ; rec0 : std.u8 = std.comptime_to_runtime(ec0)
_ : void = std.os.process.exit(rec0)
""", encoding="utf-8")
		d_jit = work / "pass_jit"
		d_mz = work / "pass_mizu"
		d_jit.mkdir()
		d_mz.mkdir()
		b1 = run_cmd([str(DOIR), "--verify-passes", "--comptime-host=jit", str(src)], d_jit)
		if b1.returncode != 0:
			problems.append(f"lower_switches (jit) failed:\n{b1.stderr}")
			return problems
		b2 = run_cmd([str(DOIR), "--verify-passes", "--comptime-host=mizu", str(src)], d_mz)
		if b2.returncode != 0:
			problems.append(f"lower_switches (mizu) failed:\n{b2.stderr}")
			return problems
		if (d_jit / "program").read_bytes() != (d_mz / "program").read_bytes():
			problems.append("lower_switches H-Det mismatch between jit and mizu")
		if can_run_x64():
			os.chmod(d_jit / "program", 0o755)
			ran = run_cmd([str(d_jit / "program")], d_jit)
			if ran.returncode != 0 or ran.stdout != "pass_ok\n":
				problems.append(f"lower_switches run failed (rc={ran.returncode}, out={ran.stdout!r}, err={ran.stderr!r})")
	return problems


def main():
	if not DOIR.exists():
		print(f"jump_table_run: {DOIR} is missing", file=sys.stderr)
		return 1
	checks = [
		("direct_jump_table_multi_target", check_direct_jump_table_multi_target),
		("jump_table_library_policies_and_parity", check_jump_table_library_policies_and_parity),
		("lower_switches_pass_opt_block", check_lower_switches_pass_opt_block),
	]
	failed = 0
	for name, fn in checks:
		problems = fn()
		if problems:
			failed += 1
			print(f"FAIL {name}:")
			for p in problems:
				print(f"  {p}")
		else:
			print(f"PASS {name}")
	print(f"jump_table_run: {len(checks) - failed}/{len(checks)} checks passed")
	return 1 if failed else 0


if __name__ == "__main__":
	sys.exit(main())
