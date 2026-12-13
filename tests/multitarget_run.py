#!/usr/bin/env python3
"""End-to-end Phase 14 multi-target tests (`roadmap.md` Phase 14).

Verifies:
1. `O-Bundle` (x86-64 Linux ELF + Mizu bytecode in one container): unpacks both
   slices, executes ELF natively and Mizu via `doir run`, verifies byte-for-byte
   identity with single-target builds, and checks `T-Split` stderr sharing metrics.
2. Executable cross-ABI `T-Bridge` + `T-Order` + `T-Device`: System V x86-64 Linux
   ELF host calls a 6-argument Win64-ABI x86-64 flat-binary kernel (sharing a
   `T-Device` helper level), mutating host stack memory across the bridge barrier
   and verifying native execution on Linux x86-64 (`exit == 42`).
3. Dual-target Linux x86-64 ELF + Windows x86-64 PE32+ (`format.pe.doir` +
   `abi.x86_64.win64.doir` + `os.windows.doir`): executes Linux ELF natively and
   verifies the PE32+ executable with `llvm-readobj`, `llvm-objdump`, and
   structural PE/COFF checks (headers, sections, `.thunk`, `.idata`, `kernel32.dll!ExitProcess`).
4. `O-Artifact` cross-target output path collision rejection.
5. Multi-target rejection diagnostics (`T-Bridge`, `T-Live`, `O-Bundle`).
"""

import os
import pathlib
import stat
import struct
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
BIN_DOIR = ROOT / "bin" / "doir"


def rel(target: pathlib.Path, base: pathlib.Path) -> str:
	return os.path.relpath(target, base).replace("\\", "/")


def run_doir(args: list[str], cwd: pathlib.Path) -> subprocess.CompletedProcess:
	return subprocess.run(
		[str(BIN_DOIR), *args],
		cwd=str(cwd),
		capture_output=True,
		text=True,
		check=False,
	)


def parse_bundle(data: bytes) -> list[tuple[int, bytes]]:
	if len(data) < 16 or data[:8] != b"DOIRBNDL":
		raise AssertionError(f"bad bundle magic: {data[:8]!r}")
	(count,) = struct.unpack_from("<Q", data, 8)
	cursor = 16
	meta: list[tuple[int, int]] = []
	for _ in range(count):
		slice_id, size = struct.unpack_from("<QQ", data, cursor)
		cursor += 16
		meta.append((slice_id, size))
	slices: list[tuple[int, bytes]] = []
	for slice_id, size in meta:
		payload = data[cursor : cursor + size]
		if len(payload) != size:
			raise AssertionError(f"truncated slice {slice_id}: expected {size}, got {len(payload)}")
		cursor += size
		slices.append((slice_id, payload))
	if cursor != len(data):
		raise AssertionError(f"trailing bundle bytes: {len(data) - cursor}")
	return slices


def check_pe32_plus_structure(pe_bytes: bytes, exe_path: pathlib.Path) -> None:
	if pe_bytes[:2] != b"MZ":
		raise AssertionError("missing MZ DOS signature")
	(e_lfanew,) = struct.unpack_from("<I", pe_bytes, 0x3C)
	if pe_bytes[e_lfanew : e_lfanew + 4] != b"PE\x00\x00":
		raise AssertionError(f"missing PE signature at 0x{e_lfanew:x}")
	machine, num_sections, _, _, _, opt_size, chars = struct.unpack_from("<HHIIIHH", pe_bytes, e_lfanew + 4)
	if machine != 0x8664:
		raise AssertionError(f"expected AMD64 (0x8664), got 0x{machine:x}")
	if opt_size != 240:
		raise AssertionError(f"expected OptionalHeader size 240, got {opt_size}")
	if (chars & 0x0002) == 0:
		raise AssertionError("IMAGE_FILE_EXECUTABLE_IMAGE not set")
	opt_off = e_lfanew + 24
	(magic,) = struct.unpack_from("<H", pe_bytes, opt_off)
	if magic != 0x020B:
		raise AssertionError(f"expected PE32+ magic 0x020B, got 0x{magic:x}")
	(entry_rva,) = struct.unpack_from("<I", pe_bytes, opt_off + 16)
	(image_base,) = struct.unpack_from("<Q", pe_bytes, opt_off + 24)
	sec_align, file_align = struct.unpack_from("<II", pe_bytes, opt_off + 32)
	if entry_rva != 0x1000 or image_base != 0x140000000 or sec_align != 0x1000 or file_align != 0x200:
		raise AssertionError(
			f"unexpected PE32+ geometry: entry=0x{entry_rva:x} base=0x{image_base:x} "
			f"sec_align=0x{sec_align:x} file_align=0x{file_align:x}"
		)
	if num_sections < 3:
		raise AssertionError(f"expected at least 3 sections (.text, .thunk, .idata), got {num_sections}")

	readobj = subprocess.run(
		["llvm-readobj", "--file-headers", "--sections", "--coff-imports", str(exe_path)],
		capture_output=True,
		text=True,
		check=False,
	)
	if readobj.returncode != 0:
		raise AssertionError(f"llvm-readobj failed:\n{readobj.stderr}\n{readobj.stdout}")
	for expected in (
		"Format: COFF-x86-64",
		"IMAGE_FILE_MACHINE_AMD64 (0x8664)",
		"Magic: 0x20B",
		"IMAGE_SUBSYSTEM_WINDOWS_CUI (0x3)",
		"Name: .text",
		"Name: .thunk",
		"Name: .idata",
		"Name: kernel32.dll",
		"Symbol: ExitProcess",
	):
		if expected not in readobj.stdout:
			raise AssertionError(f"llvm-readobj missing {expected!r}:\n{readobj.stdout}")

	objdump = subprocess.run(
		["llvm-objdump", "-d", str(exe_path)],
		capture_output=True,
		text=True,
		check=False,
	)
	if objdump.returncode != 0:
		raise AssertionError(f"llvm-objdump failed:\n{objdump.stderr}")
	for expected_insn in ("subq\t$0x20, %rsp", "0x30(%rbp)", "0x38(%rbp)"):
		if expected_insn not in objdump.stdout:
			raise AssertionError(f"Win64 disassembly missing {expected_insn!r}:\n{objdump.stdout}")


def test_o_bundle_elf_and_mizu() -> None:
	"""Test 1: O-Bundle (x86-64 Linux ELF + Mizu) execution, single-target parity, and T-Split stats."""
	with tempfile.TemporaryDirectory(prefix="doir_bundle_") as raw_tmp:
		tmp = pathlib.Path(raw_tmp)
		r_x86 = rel(ROOT / "architectures/architecture.x86.doir", tmp)
		r_sysv = rel(ROOT / "abis/abi.x86_64.sysv.doir", tmp)
		r_linux = rel(ROOT / "os/os.linux.doir", tmp)
		r_elf = rel(ROOT / "formats/format.elf.doir", tmp)
		r_mizu = rel(ROOT / "architectures/architecture.mizu.doir", tmp)
		r_mabi = rel(ROOT / "abis/abi.mizu.doir", tmp)
		r_free = rel(ROOT / "os/os.freestanding.doir", tmp)
		r_fmizu = rel(ROOT / "formats/format.mizu.doir", tmp)

		program_body = """shared_magic : compiler.pointer_sized = 12345
fib : (n: std.numbers.i64) -> std.numbers.i64 = {
	two : std.numbers.i64 = 2
	one : std.numbers.i64 = 1
	two_r : std.numbers.i64 = std.comptime_to_runtime(two)
	one_r : std.numbers.i64 = std.comptime_to_runtime(one)
	base : std.u1 = std.integer.is_less(n, two_r)
	then_blk : block = {
		_ : _ = std.block_result(n)
	}
	else_blk : block = {
		n1 : std.numbers.i64 = std.integer.subtract(n, one_r)
		n2 : std.numbers.i64 = std.integer.subtract(n, two_r)
		a : std.numbers.i64 = fib(n1)
		b : std.numbers.i64 = fib(n2)
		sum : std.numbers.i64 = std.integer.add(a, b)
		_ : _ = std.block_result(sum)
	}
	out : std.numbers.i64 = std.if(base, then_blk, else_blk)
	_ : _ = std.return(out)
}
ten : std.numbers.i64 = 10
ten_r : std.numbers.i64 = std.comptime_to_runtime(ten)
ans : std.numbers.i64 = fib(ten_r)
code : std.u8 = std.numbers.truncate(ans)
_ : void = std.os.process.exit(code)
"""

		(tmp / "backends_bundle.doir").write_text(f"""
linux_x86_backend : namespace = {{
	arch_path : compiler.byte_pointer = "{r_x86}"
	_ : compiler.pointer_sized = compiler.paste_file(arch_path)
	abi_path : compiler.byte_pointer = "{r_sysv}"
	_ : compiler.pointer_sized = compiler.paste_file(abi_path)
	os_path : compiler.byte_pointer = "{r_linux}"
	_ : compiler.pointer_sized = compiler.paste_file(os_path)
	elf_machine : compiler.pointer_sized = 62
	elf_osabi : compiler.pointer_sized = 0
	elf_interpreter : compiler.byte_pointer = "/lib64/ld-linux-x86-64.so.2"
	elf_reloc_glob_dat : compiler.pointer_sized = 6
	output_path : compiler.byte_pointer = "slice_x86.elf"
	format_path : compiler.byte_pointer = "{r_elf}"
	_ : compiler.pointer_sized = compiler.paste_file(format_path)
}}
mizu_backend : namespace = {{
	arch_path : compiler.byte_pointer = "{r_mizu}"
	_ : compiler.pointer_sized = compiler.paste_file(arch_path)
	abi_path : compiler.byte_pointer = "{r_mabi}"
	_ : compiler.pointer_sized = compiler.paste_file(abi_path)
	os_path : compiler.byte_pointer = "{r_free}"
	_ : compiler.pointer_sized = compiler.paste_file(os_path)
	output_path : compiler.byte_pointer = "slice_mizu.mizu"
	table_hash : alias = instructions.table_hash
	format_version : alias = instructions.format_version
	format_path : compiler.byte_pointer = "{r_fmizu}"
	_ : compiler.pointer_sized = compiler.paste_file(format_path)
}}
bundle_ns : namespace = {{
	emit_u64 : (sec: compiler.section, val: compiler.pointer_sized) -> void = {{
		nothing : void = void()
		zero : compiler.pointer_sized = 0
		%8 : compiler.pointer_sized = 8
		%16 : compiler.pointer_sized = 16
		%24 : compiler.pointer_sized = 24
		%32 : compiler.pointer_sized = 32
		%40 : compiler.pointer_sized = 40
		%48 : compiler.pointer_sized = 48
		%56 : compiler.pointer_sized = 56
		b0 : compiler.byte = compiler.truncate_to_byte(val)
		s1 : compiler.pointer_sized = compiler.shift_right(val, %8)
		b1 : compiler.byte = compiler.truncate_to_byte(s1)
		s2 : compiler.pointer_sized = compiler.shift_right(val, %16)
		b2 : compiler.byte = compiler.truncate_to_byte(s2)
		s3 : compiler.pointer_sized = compiler.shift_right(val, %24)
		b3 : compiler.byte = compiler.truncate_to_byte(s3)
		s4 : compiler.pointer_sized = compiler.shift_right(val, %32)
		b4 : compiler.byte = compiler.truncate_to_byte(s4)
		s5 : compiler.pointer_sized = compiler.shift_right(val, %40)
		b5 : compiler.byte = compiler.truncate_to_byte(s5)
		s6 : compiler.pointer_sized = compiler.shift_right(val, %48)
		b6 : compiler.byte = compiler.truncate_to_byte(s6)
		s7 : compiler.pointer_sized = compiler.shift_right(val, %56)
		b7 : compiler.byte = compiler.truncate_to_byte(s7)
		_ : compiler.byte = compiler.emit(sec, b0)
		_ : compiler.byte = compiler.emit(sec, b1)
		_ : compiler.byte = compiler.emit(sec, b2)
		_ : compiler.byte = compiler.emit(sec, b3)
		_ : compiler.byte = compiler.emit(sec, b4)
		_ : compiler.byte = compiler.emit(sec, b5)
		_ : compiler.byte = compiler.emit(sec, b6)
		_ : compiler.byte = compiler.emit(sec, b7)
		_ : _ = compiler.return(nothing)
	}}
	export compiler_impl : namespace = {{
		write_bundle : () -> compiler.pointer_sized = {{
			fat_name : compiler.byte_pointer = "fat"
			zero : compiler.pointer_sized = 0
			one : compiler.pointer_sized = 1
			fat : compiler.section = compiler.sections.make(fat_name, zero, one)
			magic : compiler.byte_pointer = "DOIRBNDL"
			_ : compiler.byte = compiler.emit_bytes(fat, magic)
			cnt : compiler.pointer_sized = compiler.artifacts.count()
			_ : void = emit_u64(fat, cnt)
			sl0 : compiler.pointer_sized = compiler.artifacts.slice(zero)
			sz0 : compiler.pointer_sized = compiler.artifacts.size(zero)
			sl1 : compiler.pointer_sized = compiler.artifacts.slice(one)
			sz1 : compiler.pointer_sized = compiler.artifacts.size(one)
			_ : void = emit_u64(fat, sl0)
			_ : void = emit_u64(fat, sz0)
			_ : void = emit_u64(fat, sl1)
			_ : void = emit_u64(fat, sz1)
			_ : compiler.section = compiler.artifacts.copy(fat, zero)
			_ : compiler.section = compiler.artifacts.copy(fat, one)
			out_path : compiler.byte_pointer = "universal.bundle"
			_ : compiler.section = compiler.emit_artifact(fat, out_path)
			_ : _ = compiler.return(one)
		}}
	}}
}}
export targets : namespace = {{
	export x86 : compiler.level = compiler.levels.make(linux_x86_backend)
	export mizu : compiler.level = compiler.levels.make(mizu_backend)
	export universal : compiler.level = compiler.levels.make(bundle_ns)
	_ : compiler.level = compiler.levels.lower_to(x86, compiler.levels.builtin, linux_x86_backend.machine.schedule)
	_ : compiler.level = compiler.levels.lower_to(mizu, compiler.levels.builtin, mizu_backend.machine.schedule)
	_ : compiler.level = compiler.levels.lower_to(std.level, x86, linux_x86_backend.machine.std_schedule)
	_ : compiler.level = compiler.levels.lower_to(std.level, mizu, mizu_backend.machine.std_schedule)
	_ : compiler.level = compiler.levels.bundle(universal, x86, mizu)
}}
""")
		(tmp / "backends_only_x86.doir").write_text(f"""
linux_x86_backend : namespace = {{
	arch_path : compiler.byte_pointer = "{r_x86}"
	_ : compiler.pointer_sized = compiler.paste_file(arch_path)
	abi_path : compiler.byte_pointer = "{r_sysv}"
	_ : compiler.pointer_sized = compiler.paste_file(abi_path)
	os_path : compiler.byte_pointer = "{r_linux}"
	_ : compiler.pointer_sized = compiler.paste_file(os_path)
	elf_machine : compiler.pointer_sized = 62
	elf_osabi : compiler.pointer_sized = 0
	elf_interpreter : compiler.byte_pointer = "/lib64/ld-linux-x86-64.so.2"
	elf_reloc_glob_dat : compiler.pointer_sized = 6
	output_path : compiler.byte_pointer = "solo_x86.elf"
	format_path : compiler.byte_pointer = "{r_elf}"
	_ : compiler.pointer_sized = compiler.paste_file(format_path)
}}
export targets : namespace = {{
	export x86 : compiler.level = compiler.levels.make(linux_x86_backend)
	_ : compiler.level = compiler.levels.lower_to(x86, compiler.levels.builtin, linux_x86_backend.machine.schedule)
	_ : compiler.level = compiler.levels.lower_to(std.level, x86, linux_x86_backend.machine.std_schedule)
}}
""")
		(tmp / "backends_only_mizu.doir").write_text(f"""
mizu_backend : namespace = {{
	arch_path : compiler.byte_pointer = "{r_mizu}"
	_ : compiler.pointer_sized = compiler.paste_file(arch_path)
	abi_path : compiler.byte_pointer = "{r_mabi}"
	_ : compiler.pointer_sized = compiler.paste_file(abi_path)
	os_path : compiler.byte_pointer = "{r_free}"
	_ : compiler.pointer_sized = compiler.paste_file(os_path)
	output_path : compiler.byte_pointer = "solo_mizu.mizu"
	table_hash : alias = instructions.table_hash
	format_version : alias = instructions.format_version
	format_path : compiler.byte_pointer = "{r_fmizu}"
	_ : compiler.pointer_sized = compiler.paste_file(format_path)
}}
export targets : namespace = {{
	export mizu : compiler.level = compiler.levels.make(mizu_backend)
	_ : compiler.level = compiler.levels.lower_to(mizu, compiler.levels.builtin, mizu_backend.machine.schedule)
	_ : compiler.level = compiler.levels.lower_to(std.level, mizu, mizu_backend.machine.std_schedule)
}}
""")

		(tmp / "prog_bundle.doir").write_text("// backends: backends_bundle.doir\n" + program_body)
		(tmp / "prog_x86.doir").write_text("// backends: backends_only_x86.doir\n" + program_body)
		(tmp / "prog_mizu.doir").write_text("// backends: backends_only_mizu.doir\n" + program_body)

		res_bundle = run_doir(["prog_bundle.doir"], tmp)
		if res_bundle.returncode != 0:
			raise AssertionError(f"bundle build failed:\n{res_bundle.stderr}")
		if "doir: multi-target (2 targets):" not in res_bundle.stderr:
			raise AssertionError(f"missing T-Split summary on stderr:\n{res_bundle.stderr}")
		if (tmp / "slice_x86.elf").exists() or (tmp / "slice_mizu.mizu").exists():
			raise AssertionError("O-Bundle must emit only write_bundle's artifact, not raw thin slice files")

		res_x86 = run_doir(["prog_x86.doir"], tmp)
		if res_x86.returncode != 0:
			raise AssertionError(f"solo x86 build failed:\n{res_x86.stderr}")
		if "multi-target" in res_x86.stderr:
			raise AssertionError(f"single-target build printed multi-target stats:\n{res_x86.stderr}")
		res_mizu = run_doir(["prog_mizu.mizu" if False else "prog_mizu.doir"], tmp)
		if res_mizu.returncode != 0:
			raise AssertionError(f"solo mizu build failed:\n{res_mizu.stderr}")

		slices = parse_bundle((tmp / "universal.bundle").read_bytes())
		if len(slices) != 2 or slices[0][0] != 0 or slices[1][0] != 1:
			raise AssertionError(f"unexpected bundle slices: {[(s, len(b)) for s, b in slices]}")

		solo_elf = (tmp / "solo_x86.elf").read_bytes()
		solo_mizu = (tmp / "solo_mizu.mizu").read_bytes()
		if slices[0][1] != solo_elf:
			raise AssertionError(
				f"ELF slice differs from single-target build ({len(slices[0][1])} vs {len(solo_elf)} bytes)"
			)
		if slices[1][1] != solo_mizu:
			raise AssertionError(
				f"Mizu slice differs from single-target build ({len(slices[1][1])} vs {len(solo_mizu)} bytes)"
			)

		unpacked_elf = tmp / "unpacked.elf"
		unpacked_mizu = tmp / "unpacked.mizu"
		unpacked_elf.write_bytes(slices[0][1])
		unpacked_elf.chmod(unpacked_elf.stat().st_mode | stat.S_IXUSR)
		unpacked_mizu.write_bytes(slices[1][1])

		elf_run = subprocess.run([str(unpacked_elf)], capture_output=True, check=False)
		if elf_run.returncode != 55:
			raise AssertionError(f"unpacked ELF exited with {elf_run.returncode}, expected fib(10)=55")
		mizu_run = run_doir(["run", str(unpacked_mizu)], tmp)
		if mizu_run.returncode != 0:
			raise AssertionError(f"unpacked Mizu run failed ({mizu_run.returncode}):\n{mizu_run.stderr}")
	print("multitarget_run: o_bundle_elf_and_mizu: ok")


def test_executable_cross_abi_bridge_and_t_order() -> None:
	"""Test 2: Executable SysV ELF host -> Win64 flat-binary kernel via T-Bridge, T-Order, and T-Device."""
	with tempfile.TemporaryDirectory(prefix="doir_bridge_") as raw_tmp:
		tmp = pathlib.Path(raw_tmp)
		r_x86 = rel(ROOT / "architectures/architecture.x86.doir", tmp)
		r_sysv = rel(ROOT / "abis/abi.x86_64.sysv.doir", tmp)
		r_win64 = rel(ROOT / "abis/abi.x86_64.win64.doir", tmp)
		r_linux = rel(ROOT / "os/os.linux.doir", tmp)
		r_free = rel(ROOT / "os/os.freestanding.doir", tmp)
		r_elf = rel(ROOT / "formats/format.elf.doir", tmp)
		r_flat = rel(ROOT / "formats/format.flat.doir", tmp)

		(tmp / "backends_bridge.doir").write_text(f"""
x86_common_ns : namespace = {{
	export shared_device_info : namespace = {{
		bridge_magic : compiler.pointer_sized = 58
	}}
}}
win64_kernel_backend : namespace = {{
	arch_path : compiler.byte_pointer = "{r_x86}"
	_ : compiler.pointer_sized = compiler.paste_file(arch_path)
	abi_path : compiler.byte_pointer = "{r_win64}"
	_ : compiler.pointer_sized = compiler.paste_file(abi_path)
	os_path : compiler.byte_pointer = "{r_free}"
	_ : compiler.pointer_sized = compiler.paste_file(os_path)
	output_path : compiler.byte_pointer = "win64_kernel.bin"
	format_path : compiler.byte_pointer = "{r_flat}"
	_ : compiler.pointer_sized = compiler.paste_file(format_path)
}}
linux_host_backend : namespace = {{
	arch_path : compiler.byte_pointer = "{r_x86}"
	_ : compiler.pointer_sized = compiler.paste_file(arch_path)
	abi_path : compiler.byte_pointer = "{r_sysv}"
	_ : compiler.pointer_sized = compiler.paste_file(abi_path)
	os_path : compiler.byte_pointer = "{r_linux}"
	_ : compiler.pointer_sized = compiler.paste_file(os_path)
	elf_machine : compiler.pointer_sized = 62
	elf_osabi : compiler.pointer_sized = 0
	elf_interpreter : compiler.byte_pointer = "/lib64/ld-linux-x86-64.so.2"
	elf_reloc_glob_dat : compiler.pointer_sized = 6
	output_path : compiler.byte_pointer = "bridged_app"
	format_path : compiler.byte_pointer = "{r_elf}"
	_ : compiler.pointer_sized = compiler.paste_file(format_path)
	export compiler_impl : namespace = {{
		bridges : namespace = {{
			win64_kernel : namespace = {{
				// Marshals 6 integer arguments from System V host into Win64 ABI (`rcx, rdx, r8, r9`, 2 stack args, 32B shadow space) and calls the embedded Win64 kernel bytes.
				call_t : type = (function: compiler.entity, call: compiler.entity)
				_ : type = compiler.never_comptime(call_t)
				call : call_t = {{
					zero : compiler.pointer_sized = 0
					one : compiler.pointer_sized = 1
					two : compiler.pointer_sized = 2
					three : compiler.pointer_sized = 3
					four : compiler.pointer_sized = 4
					five : compiler.pointer_sized = 5
					shadow : compiler.pointer_sized = 32
					clean : compiler.pointer_sized = 48
					op_e9 : compiler.pointer_sized = 0xE9
					op_e8 : compiler.pointer_sized = 0xE8
					// Jump over embedded Win64 kernel bytes placed inline in `.text`.
					k_size : compiler.pointer_sized = compiler.artifacts.size(zero)
					_ : compiler.pointer_sized = x64.emit_byte(op_e9)
					_ : compiler.pointer_sized = x64.emit_u32(k_size)
					k_start : compiler.pointer_sized = compiler.position(object.code)
					_ : compiler.section = compiler.artifacts.copy(object.code, zero)
					// Push 6th and 5th args onto stack (16 bytes -> preserves 16B alignment).
					a5 : compiler.entity = compiler.argument(call, five)
					r5 : compiler.assembler.register = compiler.assembler.register_for(compiler.entity, a5)
					_ : compiler.pointer_sized = x64.push_r(r5)
					a4 : compiler.entity = compiler.argument(call, four)
					r4 : compiler.assembler.register = compiler.assembler.register_for(compiler.entity, a4)
					_ : compiler.pointer_sized = x64.push_r(r4)
					// Push args 0..3 and pop into Win64 positional regs `rcx, rdx, r8, r9` conflict-free.
					a0 : compiler.entity = compiler.argument(call, zero)
					r0 : compiler.assembler.register = compiler.assembler.register_for(compiler.entity, a0)
					_ : compiler.pointer_sized = x64.push_r(r0)
					a1 : compiler.entity = compiler.argument(call, one)
					r1 : compiler.assembler.register = compiler.assembler.register_for(compiler.entity, a1)
					_ : compiler.pointer_sized = x64.push_r(r1)
					a2 : compiler.entity = compiler.argument(call, two)
					r2 : compiler.assembler.register = compiler.assembler.register_for(compiler.entity, a2)
					_ : compiler.pointer_sized = x64.push_r(r2)
					a3 : compiler.entity = compiler.argument(call, three)
					r3 : compiler.assembler.register = compiler.assembler.register_for(compiler.entity, a3)
					_ : compiler.pointer_sized = x64.push_r(r3)
					_ : compiler.pointer_sized = x64.pop_r(machine.r9)
					_ : compiler.pointer_sized = x64.pop_r(machine.r8)
					_ : compiler.pointer_sized = x64.pop_r(machine.rdx)
					_ : compiler.pointer_sized = x64.pop_r(machine.rcx)
					// Allocate 32-byte Win64 shadow space and call embedded Win64 entry.
					_ : compiler.pointer_sized = x64.sub_rsp(shadow)
					_ : compiler.pointer_sized = x64.emit_byte(op_e8)
					rel_pos : compiler.pointer_sized = compiler.position(object.code)
					next_rip : compiler.pointer_sized = std.integer.add(rel_pos, four)
					disp : compiler.pointer_sized = std.integer.subtract(k_start, next_rip)
					_ : compiler.pointer_sized = x64.emit_u32(disp)
					_ : compiler.pointer_sized = x64.add_rsp(clean)
					out : compiler.assembler.register = compiler.assembler.return_register(compiler.pointer_sized)
					_ : compiler.pointer_sized = x64.mov_rr(out, machine.rax)
				}}
			}}
		}}
	}}
}}
empty_passes : compiler.byte_pointer = ""
export targets : namespace = {{
	export x86_common : compiler.level = compiler.levels.make(x86_common_ns)
	export linux_host : compiler.level = compiler.levels.make(linux_host_backend)
	export win64_kernel : compiler.level = compiler.levels.make(win64_kernel_backend)
	_ : compiler.level = compiler.levels.lower_to(linux_host, x86_common, empty_passes)
	_ : compiler.level = compiler.levels.lower_to(win64_kernel, x86_common, empty_passes)
	_ : compiler.level = compiler.levels.lower_to(linux_host, compiler.levels.builtin, linux_host_backend.machine.schedule)
	_ : compiler.level = compiler.levels.lower_to(win64_kernel, compiler.levels.builtin, win64_kernel_backend.machine.schedule)
	_ : compiler.level = compiler.levels.lower_to(std.level, linux_host, linux_host_backend.machine.std_schedule)
	_ : compiler.level = compiler.levels.lower_to(std.level, win64_kernel, win64_kernel_backend.machine.std_schedule)
	_ : compiler.level = compiler.levels.set_host(linux_host)
}}
""")

		(tmp / "prog_bridge.doir").write_text("""// backends: backends_bridge.doir
i64_ptr : type = std.types.pointer(std.numbers.i64)
// Compiled with Win64 ABI (`abi.x86_64.win64.doir`), taking 4 reg args + 2 stack args at `[rbp+48]`/`[rbp+56]`.
mutate_and_sum : (cell: i64_ptr, a: std.numbers.i64, b: std.numbers.i64, c: std.numbers.i64, d: std.numbers.i64, e: std.numbers.i64) -> std.numbers.i64 = {
	s1 : std.numbers.i64 = std.integer.add(a, b)
	s2 : std.numbers.i64 = std.integer.add(s1, c)
	s3 : std.numbers.i64 = std.integer.add(s2, d)
	delta : std.numbers.i64 = std.integer.add(s3, e)
	old : std.numbers.i64 = std.pointers.load(cell)
	updated : std.numbers.i64 = std.integer.add(old, delta)
	_ : std.numbers.i64 = std.pointers.store(cell, updated)
	_ : _ = std.return(delta)
}
_ : _ = std.targets.compile_for(mutate_and_sum, targets.win64_kernel)

slot : i64_ptr = std.stack.allocate(std.numbers.i64)
c100 : std.numbers.i64 = 100
c1 : std.numbers.i64 = 1
c2 : std.numbers.i64 = 2
c3 : std.numbers.i64 = 3
c4 : std.numbers.i64 = 4
c5 : std.numbers.i64 = 5
c58 : std.numbers.i64 = 58
v100 : std.numbers.i64 = std.comptime_to_runtime(c100)
v1 : std.numbers.i64 = std.comptime_to_runtime(c1)
v2 : std.numbers.i64 = std.comptime_to_runtime(c2)
v3 : std.numbers.i64 = std.comptime_to_runtime(c3)
v4 : std.numbers.i64 = std.comptime_to_runtime(c4)
v5 : std.numbers.i64 = std.comptime_to_runtime(c5)
v58 : std.numbers.i64 = std.comptime_to_runtime(c58)

// Host write -> T-Bridge Win64 call (T-Order barrier) -> Host read: 115 - 15 - 58 = 42.
_ : std.numbers.i64 = std.pointers.store(slot, v100)
delta : std.numbers.i64 = mutate_and_sum(slot, v1, v2, v3, v4, v5)
after : std.numbers.i64 = std.pointers.load(slot)
diff : std.numbers.i64 = std.integer.subtract(after, delta)
ans : std.numbers.i64 = std.integer.subtract(diff, v58)
code : std.u8 = std.numbers.truncate(ans)
_ : void = std.os.process.exit(code)
""")

		res = run_doir(["prog_bridge.doir"], tmp)
		if res.returncode != 0:
			raise AssertionError(f"bridge build failed:\n{res.stderr}")
		if "doir: multi-target (2 targets):" not in res.stderr:
			raise AssertionError(f"missing T-Split summary on stderr:\n{res.stderr}")
		elf_path = tmp / "bridged_app"
		kernel_path = tmp / "win64_kernel.bin"
		if not elf_path.exists() or not kernel_path.exists():
			raise AssertionError("cooperating build did not emit both bridged_app and win64_kernel.bin")
		elf_path.chmod(elf_path.stat().st_mode | stat.S_IXUSR)
		ran = subprocess.run([str(elf_path)], capture_output=True, check=False)
		if ran.returncode != 42:
			raise AssertionError(f"bridged SysV->Win64 executable returned {ran.returncode}, expected 42")
	print("multitarget_run: executable_cross_abi_bridge_and_t_order: ok")


def test_dual_target_linux_elf_and_windows_pe() -> None:
	"""Test 3: Dual-target Linux x86-64 ELF + Windows x86-64 PE32+ bundle."""
	with tempfile.TemporaryDirectory(prefix="doir_elf_pe_") as raw_tmp:
		tmp = pathlib.Path(raw_tmp)
		r_x86 = rel(ROOT / "architectures/architecture.x86.doir", tmp)
		r_sysv = rel(ROOT / "abis/abi.x86_64.sysv.doir", tmp)
		r_win64 = rel(ROOT / "abis/abi.x86_64.win64.doir", tmp)
		r_linux = rel(ROOT / "os/os.linux.doir", tmp)
		r_windows = rel(ROOT / "os/os.windows.doir", tmp)
		r_elf = rel(ROOT / "formats/format.elf.doir", tmp)
		r_pe = rel(ROOT / "formats/format.pe.doir", tmp)

		(tmp / "backends_dual.doir").write_text(f"""
linux_backend : namespace = {{
	arch_path : compiler.byte_pointer = "{r_x86}"
	_ : compiler.pointer_sized = compiler.paste_file(arch_path)
	abi_path : compiler.byte_pointer = "{r_sysv}"
	_ : compiler.pointer_sized = compiler.paste_file(abi_path)
	os_path : compiler.byte_pointer = "{r_linux}"
	_ : compiler.pointer_sized = compiler.paste_file(os_path)
	elf_machine : compiler.pointer_sized = 62
	elf_osabi : compiler.pointer_sized = 0
	elf_interpreter : compiler.byte_pointer = "/lib64/ld-linux-x86-64.so.2"
	elf_reloc_glob_dat : compiler.pointer_sized = 6
	output_path : compiler.byte_pointer = "app_linux"
	format_path : compiler.byte_pointer = "{r_elf}"
	_ : compiler.pointer_sized = compiler.paste_file(format_path)
}}
windows_backend : namespace = {{
	arch_path : compiler.byte_pointer = "{r_x86}"
	_ : compiler.pointer_sized = compiler.paste_file(arch_path)
	abi_path : compiler.byte_pointer = "{r_win64}"
	_ : compiler.pointer_sized = compiler.paste_file(abi_path)
	os_path : compiler.byte_pointer = "{r_windows}"
	_ : compiler.pointer_sized = compiler.paste_file(os_path)
	pe_machine : compiler.pointer_sized = 0x8664
	pe_subsystem : compiler.pointer_sized = 3
	output_path : compiler.byte_pointer = "app_win64.exe"
	format_path : compiler.byte_pointer = "{r_pe}"
	_ : compiler.pointer_sized = compiler.paste_file(format_path)
}}
bundle_ns : namespace = {{
	emit_u64 : (sec: compiler.section, val: compiler.pointer_sized) -> void = {{
		nothing : void = void()
		%8 : compiler.pointer_sized = 8
		%16 : compiler.pointer_sized = 16
		%24 : compiler.pointer_sized = 24
		%32 : compiler.pointer_sized = 32
		%40 : compiler.pointer_sized = 40
		%48 : compiler.pointer_sized = 48
		%56 : compiler.pointer_sized = 56
		b0 : compiler.byte = compiler.truncate_to_byte(val)
		s1 : compiler.pointer_sized = compiler.shift_right(val, %8)
		b1 : compiler.byte = compiler.truncate_to_byte(s1)
		s2 : compiler.pointer_sized = compiler.shift_right(val, %16)
		b2 : compiler.byte = compiler.truncate_to_byte(s2)
		s3 : compiler.pointer_sized = compiler.shift_right(val, %24)
		b3 : compiler.byte = compiler.truncate_to_byte(s3)
		s4 : compiler.pointer_sized = compiler.shift_right(val, %32)
		b4 : compiler.byte = compiler.truncate_to_byte(s4)
		s5 : compiler.pointer_sized = compiler.shift_right(val, %40)
		b5 : compiler.byte = compiler.truncate_to_byte(s5)
		s6 : compiler.pointer_sized = compiler.shift_right(val, %48)
		b6 : compiler.byte = compiler.truncate_to_byte(s6)
		s7 : compiler.pointer_sized = compiler.shift_right(val, %56)
		b7 : compiler.byte = compiler.truncate_to_byte(s7)
		_ : compiler.byte = compiler.emit(sec, b0)
		_ : compiler.byte = compiler.emit(sec, b1)
		_ : compiler.byte = compiler.emit(sec, b2)
		_ : compiler.byte = compiler.emit(sec, b3)
		_ : compiler.byte = compiler.emit(sec, b4)
		_ : compiler.byte = compiler.emit(sec, b5)
		_ : compiler.byte = compiler.emit(sec, b6)
		_ : compiler.byte = compiler.emit(sec, b7)
		_ : _ = compiler.return(nothing)
	}}
	export compiler_impl : namespace = {{
		write_bundle : () -> compiler.pointer_sized = {{
			fat_name : compiler.byte_pointer = "fat"
			zero : compiler.pointer_sized = 0
			one : compiler.pointer_sized = 1
			fat : compiler.section = compiler.sections.make(fat_name, zero, one)
			magic : compiler.byte_pointer = "DOIRBNDL"
			_ : compiler.byte = compiler.emit_bytes(fat, magic)
			cnt : compiler.pointer_sized = compiler.artifacts.count()
			_ : void = emit_u64(fat, cnt)
			sl0 : compiler.pointer_sized = compiler.artifacts.slice(zero)
			sz0 : compiler.pointer_sized = compiler.artifacts.size(zero)
			sl1 : compiler.pointer_sized = compiler.artifacts.slice(one)
			sz1 : compiler.pointer_sized = compiler.artifacts.size(one)
			_ : void = emit_u64(fat, sl0)
			_ : void = emit_u64(fat, sz0)
			_ : void = emit_u64(fat, sl1)
			_ : void = emit_u64(fat, sz1)
			_ : compiler.section = compiler.artifacts.copy(fat, zero)
			_ : compiler.section = compiler.artifacts.copy(fat, one)
			out_path : compiler.byte_pointer = "dual.bundle"
			_ : compiler.section = compiler.emit_artifact(fat, out_path)
			_ : _ = compiler.return(one)
		}}
	}}
}}
export targets : namespace = {{
	export linux : compiler.level = compiler.levels.make(linux_backend)
	export windows : compiler.level = compiler.levels.make(windows_backend)
	export dual : compiler.level = compiler.levels.make(bundle_ns)
	_ : compiler.level = compiler.levels.lower_to(linux, compiler.levels.builtin, linux_backend.machine.schedule)
	_ : compiler.level = compiler.levels.lower_to(windows, compiler.levels.builtin, windows_backend.machine.schedule)
	_ : compiler.level = compiler.levels.lower_to(std.level, linux, linux_backend.machine.std_schedule)
	_ : compiler.level = compiler.levels.lower_to(std.level, windows, windows_backend.machine.std_schedule)
	_ : compiler.level = compiler.levels.bundle(dual, linux, windows)
}}
""")

		(tmp / "prog_dual.doir").write_text("""// backends: backends_dual.doir
add6 : (a: std.numbers.i64, b: std.numbers.i64, c: std.numbers.i64, d: std.numbers.i64, e: std.numbers.i64, f: std.numbers.i64) -> std.numbers.i64 = {
	s1 : std.numbers.i64 = std.integer.add(a, b)
	s2 : std.numbers.i64 = std.integer.add(s1, c)
	s3 : std.numbers.i64 = std.integer.add(s2, d)
	s4 : std.numbers.i64 = std.integer.add(s3, e)
	s5 : std.numbers.i64 = std.integer.add(s4, f)
	_ : _ = std.return(s5)
}
c1 : std.numbers.i64 = 1
c2 : std.numbers.i64 = 2
c3 : std.numbers.i64 = 3
c4 : std.numbers.i64 = 4
c5 : std.numbers.i64 = 10
c6 : std.numbers.i64 = 22
r1 : std.numbers.i64 = std.comptime_to_runtime(c1)
r2 : std.numbers.i64 = std.comptime_to_runtime(c2)
r3 : std.numbers.i64 = std.comptime_to_runtime(c3)
r4 : std.numbers.i64 = std.comptime_to_runtime(c4)
r5 : std.numbers.i64 = std.comptime_to_runtime(c5)
r6 : std.numbers.i64 = std.comptime_to_runtime(c6)
total : std.numbers.i64 = add6(r1, r2, r3, r4, r5, r6)
code : std.u8 = std.numbers.truncate(total)
_ : void = std.os.process.exit(code)
""")

		res = run_doir(["prog_dual.doir"], tmp)
		if res.returncode != 0:
			raise AssertionError(f"dual ELF+PE build failed:\n{res.stderr}")
		slices = parse_bundle((tmp / "dual.bundle").read_bytes())
		if len(slices) != 2:
			raise AssertionError(f"expected 2 slices, got {len(slices)}")

		elf_path = tmp / "slice_linux"
		pe_path = tmp / "slice_win64.exe"
		elf_path.write_bytes(slices[0][1])
		elf_path.chmod(elf_path.stat().st_mode | stat.S_IXUSR)
		pe_path.write_bytes(slices[1][1])

		elf_run = subprocess.run([str(elf_path)], capture_output=True, check=False)
		if elf_run.returncode != 42:
			raise AssertionError(f"dual-target Linux ELF exited with {elf_run.returncode}, expected 42")
		check_pe32_plus_structure(slices[1][1], pe_path)
	print("multitarget_run: dual_target_linux_elf_and_windows_pe: ok")


def test_o_artifact_cross_target_collision() -> None:
	"""Test 4: O-Artifact rejects two cooperating targets writing the same output path."""
	with tempfile.TemporaryDirectory(prefix="doir_collide_") as raw_tmp:
		tmp = pathlib.Path(raw_tmp)
		r_x86 = rel(ROOT / "architectures/architecture.x86.doir", tmp)
		r_sysv = rel(ROOT / "abis/abi.x86_64.sysv.doir", tmp)
		r_win64 = rel(ROOT / "abis/abi.x86_64.win64.doir", tmp)
		r_free = rel(ROOT / "os/os.freestanding.doir", tmp)
		r_flat = rel(ROOT / "formats/format.flat.doir", tmp)

		(tmp / "backends_collide.doir").write_text(f"""
b_backend : namespace = {{
	arch_path : compiler.byte_pointer = "{r_x86}"
	_ : compiler.pointer_sized = compiler.paste_file(arch_path)
	abi_path : compiler.byte_pointer = "{r_win64}"
	_ : compiler.pointer_sized = compiler.paste_file(abi_path)
	os_path : compiler.byte_pointer = "{r_free}"
	_ : compiler.pointer_sized = compiler.paste_file(os_path)
	output_path : compiler.byte_pointer = "same.bin"
	format_path : compiler.byte_pointer = "{r_flat}"
	_ : compiler.pointer_sized = compiler.paste_file(format_path)
}}
a_backend : namespace = {{
	arch_path : compiler.byte_pointer = "{r_x86}"
	_ : compiler.pointer_sized = compiler.paste_file(arch_path)
	abi_path : compiler.byte_pointer = "{r_sysv}"
	_ : compiler.pointer_sized = compiler.paste_file(abi_path)
	os_path : compiler.byte_pointer = "{r_free}"
	_ : compiler.pointer_sized = compiler.paste_file(os_path)
	output_path : compiler.byte_pointer = "same.bin"
	format_path : compiler.byte_pointer = "{r_flat}"
	_ : compiler.pointer_sized = compiler.paste_file(format_path)
	export compiler_impl : namespace = {{
		bridges : namespace = {{
			b : namespace = {{
				call_t : type = (function: compiler.entity, call: compiler.entity)
				_ : type = compiler.never_comptime(call_t)
				call : call_t = {{
					nop : compiler.pointer_sized = 0x90
					_ : compiler.pointer_sized = x64.emit_byte(nop)
				}}
			}}
		}}
	}}
}}
export targets : namespace = {{
	export a : compiler.level = compiler.levels.make(a_backend)
	export b : compiler.level = compiler.levels.make(b_backend)
	_ : compiler.level = compiler.levels.lower_to(a, compiler.levels.builtin, a_backend.machine.schedule)
	_ : compiler.level = compiler.levels.lower_to(b, compiler.levels.builtin, b_backend.machine.schedule)
	_ : compiler.level = compiler.levels.lower_to(std.level, a, a_backend.machine.std_schedule)
	_ : compiler.level = compiler.levels.lower_to(std.level, b, b_backend.machine.std_schedule)
	_ : compiler.level = compiler.levels.set_host(a)
}}
""")
		(tmp / "prog_collide.doir").write_text("""// backends: backends_collide.doir
fn_b : (x: std.u8) -> std.u8 = {
	_ : _ = std.return(x)
}
_ : _ = std.targets.compile_for(fn_b, targets.b)
seed : std.u8 = 1
val : std.u8 = std.comptime_to_runtime(seed)
out : std.u8 = fn_b(val)
_ : _ = std.halt()
""")
		res = run_doir(["prog_collide.doir"], tmp)
		if res.returncode == 0 or "O-Artifact" not in res.stderr or "same.bin" not in res.stderr:
			raise AssertionError(f"expected O-Artifact collision for same.bin, got rc={res.returncode}:\n{res.stderr}")
	print("multitarget_run: o_artifact_cross_target_collision: ok")


def test_rejection_diagnostics() -> None:
	"""Test 5: Verifies diagnostic clarity for T-Bridge, T-Live, and O-Bundle rejections."""
	cases = [
		("tests/conformance/T-Bridge.program-no-bridge.reject.doir", ("T-Bridge", "`a`", "`b`")),
		("tests/conformance/T-Bridge.program-callee-on-several.reject.doir", ("T-Bridge", "`a`")),
		("tests/conformance/O-Bundle.program-cross-slice.reject.doir", ("O-Bundle", "`a`", "`b`")),
		("tests/conformance/T-Live.dead-declaration.reject.doir", ("T-Live",)),
		("tests/conformance/T-Live.unknown-target.reject.doir", ("T-Live",)),
	]
	for rel_case, required in cases:
		res = run_doir(["check", rel_case], ROOT)
		if res.returncode == 0:
			raise AssertionError(f"expected {rel_case} to fail, but it succeeded")
		for needle in required:
			if needle not in res.stderr:
				raise AssertionError(f"{rel_case} stderr missing {needle!r}:\n{res.stderr}")
	print("multitarget_run: rejection_diagnostics: ok")


def main() -> int:
	if not BIN_DOIR.exists():
		print(f"multitarget_run: missing {BIN_DOIR}; run `dub build` first", file=sys.stderr)
		return 1
	test_o_bundle_elf_and_mizu()
	test_executable_cross_abi_bridge_and_t_order()
	test_dual_target_linux_elf_and_windows_pe()
	test_o_artifact_cross_target_collision()
	test_rejection_diagnostics()
	print("multitarget_run: all 5 multi-target suites passed.")
	return 0


if __name__ == "__main__":
	sys.exit(main())
