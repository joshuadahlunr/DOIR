#!/usr/bin/env python3
"""Phase 15 end-to-end standard library (`std`) and `std.os` integration suite (`roadmap.md` Phase 15).

Verifies:
1. Single multi-target build compiling `tests/test_standard.doir` over `x86_64` (ELF64,
   SSE2 hardware floats), `x86_32` (ELF32, minimal primitives + software emulated integers
   & IEEE-754 `f32`, `u64`/`i64`/`f64` dropped via `T-Optional` `C-Splice`), and `mizu`
   (Mizu VM), checking four-way bit-for-bit `f32` parity (NaN payloads aside) across
   `x86_64`, `x86_32`, `mizu`, `DOIRcore` native `std`, and Python's IEEE-754 oracle.
2. Live `std.os` on Linux `x86_64` and `x86_32`: `OS-Comptime` `page_size()`, emulated
   `std.os.files.print` / `write_all` / `size` / `read_all`, file `open`/`seek`/`close`/`remove`,
   `std.os.heap.{allocate, reallocate, free}`, and `std.os.threads.{create_lock, create, acquire,
   release, join, free_lock}` using `std.functions.address`.
3. Freestanding Mizu `std.os`: `OS-Comptime` `page_size()` reads the build host's page size,
   while runtime `files.open` and `threads.start` return `-std.os.errors.unsupported` and
   `heap.allocate` returns null (`OS-Unsupported`).
4. Windows x86-64 PE32+ cross-compile over `os/os.windows.doir` + `abis/abi.x86_64.win64.doir`
   + `formats/format.pe.doir` exercising `std.os`.
"""

import math
import os
import pathlib
import platform
import shutil
import stat
import struct
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
BIN_DOIR = ROOT / "bin" / ("doir.exe" if os.name == "nt" else "doir")
TEST_STANDARD = ROOT / "tests" / "test_standard.doir"


def rel(target: pathlib.Path, base: pathlib.Path) -> str:
	return os.path.relpath(target, base).replace("\\", "/")


def run_doir(args: list[str], cwd: pathlib.Path, timeout: int = 180) -> subprocess.CompletedProcess:
	return subprocess.run(
		[str(BIN_DOIR), *args],
		cwd=str(cwd),
		capture_output=True,
		text=True,
		timeout=timeout,
		check=False,
	)


def can_execute_linux_x64() -> bool:
	return sys.platform == "linux" and platform.machine() in ("x86_64", "AMD64")


def can_execute_linux_x32() -> bool:
	return can_execute_linux_x64() and pathlib.Path("/lib/ld-linux.so.2").exists()


def f32_from_bits(bits: int) -> float:
	return struct.unpack("<f", struct.pack("<I", bits & 0xFFFFFFFF))[0]


def f32_to_bits(val: float) -> int:
	try:
		return struct.unpack("<I", struct.pack("<f", val))[0]
	except OverflowError:
		return 0xFF800000 if math.copysign(1.0, val) < 0 else 0x7F800000


def f32_trunc_to_i32_bits(val: float) -> int:
	return int(math.trunc(val)) & 0xFFFFFFFF


def compute_python_f32_digest() -> int:
	"""Independently computes the expected 32-bit FNV-1a digest of every `f32` case in `test_standard.doir`."""
	pzero = 0x00000000
	nzero = 0x80000000
	one = 0x3F800000
	m1 = 0xBF800000
	two = 0x40000000
	three = 0x40400000
	four = 0x40800000
	v1p5 = 0x3FC00000
	v2p25 = 0x40100000
	vm3p5 = 0xC0600000
	v1p25 = 0x3FA00000
	v5p5 = 0x40B00000
	v3p5 = 0x40600000
	vm2p5 = 0xC0200000
	v7p0 = 0x40E00000
	v0p1 = 0x3DCCCCCD
	v0p2 = 0x3E4CCCCD
	v2p24 = 0x4B800000
	v2p24p2 = 0x4B800001
	sub1 = 0x00000001
	submax = 0x007FFFFF
	minnorm = 0x00800000
	big = 0x7F000000
	pinf = 0x7F800000
	ninf = 0xFF800000
	canon_nan = 0x7FC00000

	def add(a: int, b: int) -> int:
		return f32_to_bits(f32_from_bits(a) + f32_from_bits(b))

	def sub(a: int, b: int) -> int:
		return f32_to_bits(f32_from_bits(a) - f32_from_bits(b))

	def mul(a: int, b: int) -> int:
		return f32_to_bits(f32_from_bits(a) * f32_from_bits(b))

	def div(a: int, b: int) -> int:
		fa, fb = f32_from_bits(a), f32_from_bits(b)
		if fb == 0.0:
			sign = (a ^ b) & 0x80000000
			return sign | 0x7F800000
		return f32_to_bits(fa / fb)

	def rem(a: int, b: int) -> int:
		return f32_to_bits(math.fmod(f32_from_bits(a), f32_from_bits(b)))

	def neg(a: int) -> int:
		return a ^ 0x80000000

	def fmax(a: int, b: int) -> int:
		fa, fb = f32_from_bits(a), f32_from_bits(b)
		return f32_to_bits(fa if fa >= fb else fb)

	def fmin(a: int, b: int) -> int:
		fa, fb = f32_from_bits(a), f32_from_bits(b)
		return f32_to_bits(fa if fa <= fb else fb)

	def fsqrt(a: int) -> int:
		if a == nzero:
			return nzero
		if a == pinf:
			return pinf
		return f32_to_bits(math.sqrt(f32_from_bits(a)))

	words = [
		add(v1p5, v2p25),
		add(vm3p5, v1p25),
		add(one, m1),
		add(nzero, nzero),
		add(nzero, pzero),
		add(v2p24, one),
		add(v2p24p2, one),
		add(sub1, sub1),
		add(submax, sub1),
		add(pinf, one),
		canon_nan,
		sub(v5p5, v2p25),
		sub(nzero, pzero),
		mul(v3p5, vm2p5),
		mul(nzero, v5p5),
		mul(v0p1, v0p2),
		mul(sub1, four),
		mul(big, four),
		canon_nan,
		div(v7p0, two),
		div(one, three),
		div(m1, three),
		div(one, pzero),
		div(one, nzero),
		div(minnorm, two),
		canon_nan,
		rem(v5p5, v2p25),
		rem(vm3p5, v1p5),
		neg(pzero),
		neg(nzero),
		neg(v3p5),
		fmax(vm3p5, v2p25),
		fmin(vm3p5, v2p25),
		fsqrt(v2p25),
		fsqrt(two),
		fsqrt(nzero),
		fsqrt(pinf),
		canon_nan,
		f32_to_bits(float(-42)),
		f32_to_bits(float(3000000001)),
		f32_trunc_to_i32_bits(f32_from_bits(vm3p5)),
		int(math.trunc(f32_from_bits(v7p0))) & 0xFFFFFFFF,
		78,
		41,
		434,
		514,
	]
	h = 2166136261
	for word in words:
		h = ((h ^ (word & 0xFFFFFFFF)) * 16777619) & 0xFFFFFFFF
	return h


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


def bundle_ns_snippet(slice_count: int, out_name: str) -> str:
	idx_lines = "\n".join(f"\t\t\tc{i} : compiler.pointer_sized = {i}" for i in range(slice_count))
	meta_lines = "\n".join(
		f"\t\t\tsl{i} : compiler.pointer_sized = compiler.artifacts.slice(c{i})\n"
		f"\t\t\tsz{i} : compiler.pointer_sized = compiler.artifacts.size(c{i})\n"
		f"\t\t\t_ : void = emit_u64(fat, sl{i})\n"
		f"\t\t\t_ : void = emit_u64(fat, sz{i})"
		for i in range(slice_count)
	)
	copy_lines = "\n".join(
		f"\t\t\t_ : compiler.section = compiler.artifacts.copy(fat, c{i})"
		for i in range(slice_count)
	)
	return f"""bundle_ns : namespace = {{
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
{idx_lines}
{meta_lines}
{copy_lines}
			out_path : compiler.byte_pointer = "{out_name}"
			_ : compiler.section = compiler.emit_artifact(fat, out_path)
			_ : _ = compiler.return(one)
		}}
	}}
}}"""


def check_readelf_class(binary: pathlib.Path, expected_class: str, expected_machine: str) -> None:
	readelf = shutil.which("readelf")
	if readelf is None:
		return
	ran = subprocess.run([readelf, "-a", str(binary)], capture_output=True, text=True, timeout=30, check=False)
	if ran.returncode != 0 or ran.stderr.strip():
		raise AssertionError(f"{binary.name}: `readelf -a` failed/warned: {ran.stderr.strip()}")
	if expected_class not in ran.stdout or expected_machine not in ran.stdout:
		raise AssertionError(f"{binary.name}: expected {expected_class}/{expected_machine} in readelf output")


def test_multi_target_standard() -> None:
	"""Test 1: One multi-target build of `tests/test_standard.doir` across `x86_64`, `x86_32`, and `mizu`."""
	expected_digest = compute_python_f32_digest()
	expected_hex = f"{expected_digest:08x}"

	with tempfile.TemporaryDirectory(prefix="doir_std_multi_") as raw_tmp:
		tmp = pathlib.Path(raw_tmp)
		r_x86 = rel(ROOT / "architectures/architecture.x86.doir", tmp)
		r_sysv64 = rel(ROOT / "abis/abi.x86_64.sysv.doir", tmp)
		r_sysv32 = rel(ROOT / "abis/abi.x86_32.sysv.doir", tmp)
		r_linux = rel(ROOT / "os/os.linux.doir", tmp)
		r_elf = rel(ROOT / "formats/format.elf.doir", tmp)
		r_mizu = rel(ROOT / "architectures/architecture.mizu.doir", tmp)
		r_mabi = rel(ROOT / "abis/abi.mizu.doir", tmp)
		r_free = rel(ROOT / "os/os.freestanding.doir", tmp)
		r_fmizu = rel(ROOT / "formats/format.mizu.doir", tmp)

		(tmp / "backends_three.doir").write_text(f"""
x64_linux : namespace = {{
	arch_path : compiler.byte_pointer = "{r_x86}"
	_ : compiler.pointer_sized = compiler.paste_file(arch_path)
	abi_path : compiler.byte_pointer = "{r_sysv64}"
	_ : compiler.pointer_sized = compiler.paste_file(abi_path)
	os_path : compiler.byte_pointer = "{r_linux}"
	_ : compiler.pointer_sized = compiler.paste_file(os_path)
	output_path : compiler.byte_pointer = "std_x64.elf"
	elf_machine : compiler.pointer_sized = 62
	elf_osabi : compiler.pointer_sized = 0
	elf_interpreter : compiler.byte_pointer = "/lib64/ld-linux-x86-64.so.2"
	elf_reloc_glob_dat : compiler.pointer_sized = 6
	format_path : compiler.byte_pointer = "{r_elf}"
	_ : compiler.pointer_sized = compiler.paste_file(format_path)
}}
x32_linux : namespace = {{
	arch_path : compiler.byte_pointer = "{r_x86}"
	_ : compiler.pointer_sized = compiler.paste_file(arch_path)
	abi_path : compiler.byte_pointer = "{r_sysv32}"
	_ : compiler.pointer_sized = compiler.paste_file(abi_path)
	os_path : compiler.byte_pointer = "{r_linux}"
	_ : compiler.pointer_sized = compiler.paste_file(os_path)
	output_path : compiler.byte_pointer = "std_x32.elf"
	elf_machine : compiler.pointer_sized = 3
	elf_osabi : compiler.pointer_sized = 0
	elf_interpreter : compiler.byte_pointer = "/lib/ld-linux.so.2"
	elf_reloc_glob_dat : compiler.pointer_sized = 6
	format_path : compiler.byte_pointer = "{r_elf}"
	_ : compiler.pointer_sized = compiler.paste_file(format_path)
}}
mizu_free : namespace = {{
	arch_path : compiler.byte_pointer = "{r_mizu}"
	_ : compiler.pointer_sized = compiler.paste_file(arch_path)
	abi_path : compiler.byte_pointer = "{r_mabi}"
	_ : compiler.pointer_sized = compiler.paste_file(abi_path)
	os_path : compiler.byte_pointer = "{r_free}"
	_ : compiler.pointer_sized = compiler.paste_file(os_path)
	output_path : compiler.byte_pointer = "std_mizu.mizu"
	table_hash : alias = instructions.table_hash
	format_version : alias = instructions.format_version
	format_path : compiler.byte_pointer = "{r_fmizu}"
	_ : compiler.pointer_sized = compiler.paste_file(format_path)
}}
{bundle_ns_snippet(3, "std_three.bundle")}
export targets : namespace = {{
	export x64 : compiler.level = compiler.levels.make(x64_linux)
	export x32 : compiler.level = compiler.levels.make(x32_linux)
	export mizu : compiler.level = compiler.levels.make(mizu_free)
	export universal : compiler.level = compiler.levels.make(bundle_ns)
	_ : compiler.level = compiler.levels.lower_to(x64, compiler.levels.builtin, x64_linux.machine.schedule)
	_ : compiler.level = compiler.levels.lower_to(x32, compiler.levels.builtin, x32_linux.machine.schedule)
	_ : compiler.level = compiler.levels.lower_to(mizu, compiler.levels.builtin, mizu_free.machine.schedule)
	_ : compiler.level = compiler.levels.lower_to(std.level, x64, x64_linux.machine.std_schedule)
	_ : compiler.level = compiler.levels.lower_to(std.level, x32, x32_linux.machine.std_schedule)
	_ : compiler.level = compiler.levels.lower_to(std.level, mizu, mizu_free.machine.std_schedule)
	_ : compiler.level = compiler.levels.bundle(universal, x64, x32, mizu)
}}
""")

		source_text = TEST_STANDARD.read_text()
		(tmp / "test_standard_multi.doir").write_text("// backends: backends_three.doir\n" + source_text)

		built = run_doir(["test_standard_multi.doir"], tmp, timeout=240)
		if built.returncode != 0:
			raise AssertionError(f"3-target std build failed (exit {built.returncode}):\n{built.stderr}\n{built.stdout}")
		if "doir: multi-target (3 targets):" not in built.stderr:
			raise AssertionError(f"missing 3-target T-Split stderr summary:\n{built.stderr}")

		bundle_path = tmp / "std_three.bundle"
		if not bundle_path.exists():
			raise AssertionError("missing expected 3-target bundle `std_three.bundle`")
		slices = parse_bundle(bundle_path.read_bytes())
		if len(slices) != 3 or [s for s, _ in slices] != [0, 1, 2]:
			raise AssertionError(f"unexpected 3-target bundle slices: {[(s, len(b)) for s, b in slices]}")

		elf64 = tmp / "std_x64.elf"
		elf32 = tmp / "std_x32.elf"
		mizu_bin = tmp / "std_mizu.mizu"
		elf64.write_bytes(slices[0][1])
		elf32.write_bytes(slices[1][1])
		mizu_bin.write_bytes(slices[2][1])

		check_readelf_class(elf64, "ELF64", "X86-64")
		check_readelf_class(elf32, "ELF32", "Intel 80386")

		if can_execute_linux_x64():
			elf64.chmod(elf64.stat().st_mode | stat.S_IXUSR)
			ran64 = subprocess.run([str(elf64)], capture_output=True, text=True, timeout=30, check=False)
			if ran64.returncode != 0:
				raise AssertionError(f"x86_64 std suite failed with check code {ran64.returncode} (stdout={ran64.stdout!r})")
			if ran64.stdout.strip() != f"STD_OK:64:{expected_hex}":
				raise AssertionError(f"x86_64 digest mismatch: got {ran64.stdout!r}, expected STD_OK:64:{expected_hex}")

		if can_execute_linux_x32():
			elf32.chmod(elf32.stat().st_mode | stat.S_IXUSR)
			ran32 = subprocess.run([str(elf32)], capture_output=True, text=True, timeout=30, check=False)
			if ran32.returncode != 0:
				raise AssertionError(f"x86_32 emulated std suite failed with check code {ran32.returncode} (stdout={ran32.stdout!r})")
			if ran32.stdout.strip() != f"STD_OK:32:{expected_hex}":
				raise AssertionError(f"x86_32 software-f32 digest mismatch: got {ran32.stdout!r}, expected STD_OK:32:{expected_hex}")

		ran_mizu = run_doir(["run", str(mizu_bin)], tmp, timeout=60)
		if ran_mizu.returncode != 0:
			raise AssertionError(f"mizu std suite trapped/failed:\n{ran_mizu.stderr}\n{ran_mizu.stdout}")

		# Direct Mizu digest echo check (independently reads Mizu's runtime 32-bit FNV-1a digest via `mizu.debug_print`).
		(tmp / "backends_mizu_only.doir").write_text(f"""
mizu_free : namespace = {{
	arch_path : compiler.byte_pointer = "{r_mizu}"
	_ : compiler.pointer_sized = compiler.paste_file(arch_path)
	abi_path : compiler.byte_pointer = "{r_mabi}"
	_ : compiler.pointer_sized = compiler.paste_file(abi_path)
	os_path : compiler.byte_pointer = "{r_free}"
	_ : compiler.pointer_sized = compiler.paste_file(os_path)
	output_path : compiler.byte_pointer = "std_mizu_echo.mizu"
	table_hash : alias = instructions.table_hash
	format_version : alias = instructions.format_version
	format_path : compiler.byte_pointer = "{r_fmizu}"
	_ : compiler.pointer_sized = compiler.paste_file(format_path)
}}
export targets : namespace = {{
	export mizu : compiler.level = compiler.levels.make(mizu_free)
	_ : compiler.level = compiler.levels.lower_to(mizu, compiler.levels.builtin, mizu_free.machine.schedule)
	_ : compiler.level = compiler.levels.lower_to(std.level, mizu, mizu_free.machine.std_schedule)
}}
""")
		mizu_echo_src = source_text.replace(
			"ok_exit_r : std.u8 = std.comptime_to_runtime(ok_exit)",
			"_ : void = mizu.debug_print(target_width)\n\t\t_ : void = mizu.debug_print(digest)\n\t\tok_exit_r : std.u8 = std.comptime_to_runtime(ok_exit)",
		)
		(tmp / "test_standard_mizu_echo.doir").write_text("// backends: backends_mizu_only.doir\n" + mizu_echo_src)
		built_echo = run_doir(["test_standard_mizu_echo.doir"], tmp, timeout=120)
		if built_echo.returncode != 0:
			raise AssertionError(f"mizu echo build failed:\n{built_echo.stderr}")
		ran_echo = run_doir(["run", str(tmp / "std_mizu_echo.mizu")], tmp, timeout=60)
		if ran_echo.returncode != 0:
			raise AssertionError(f"mizu echo run failed:\n{ran_echo.stderr}")
		lines = [line.strip() for line in ran_echo.stdout.splitlines() if line.strip()]
		if len(lines) < 2 or not lines[0].startswith("u64 = 64,") or not lines[1].startswith(f"u64 = {expected_digest},"):
			raise AssertionError(f"mizu printed unexpected width/digest (expected 64 and {expected_digest}):\n{ran_echo.stdout}")

	print(f"std_run: multi_target_standard (x86_64 + x86_32 emulated + mizu, f32 digest {expected_hex}): ok")


def test_os_linux_live() -> None:
	"""Test 2: Live `std.os` (print, files, heap, threads + lock, OS-Comptime page_size) on x86_64 and x86_32."""
	with tempfile.TemporaryDirectory(prefix="doir_os_linux_") as raw_tmp:
		tmp = pathlib.Path(raw_tmp)
		r_x86 = rel(ROOT / "architectures/architecture.x86.doir", tmp)
		r_sysv64 = rel(ROOT / "abis/abi.x86_64.sysv.doir", tmp)
		r_sysv32 = rel(ROOT / "abis/abi.x86_32.sysv.doir", tmp)
		r_linux = rel(ROOT / "os/os.linux.doir", tmp)
		r_elf = rel(ROOT / "formats/format.elf.doir", tmp)

		(tmp / "backends_linux_dual.doir").write_text(f"""
x64_linux : namespace = {{
	arch_path : compiler.byte_pointer = "{r_x86}"
	_ : compiler.pointer_sized = compiler.paste_file(arch_path)
	abi_path : compiler.byte_pointer = "{r_sysv64}"
	_ : compiler.pointer_sized = compiler.paste_file(abi_path)
	os_path : compiler.byte_pointer = "{r_linux}"
	_ : compiler.pointer_sized = compiler.paste_file(os_path)
	output_path : compiler.byte_pointer = "os_x64.elf"
	elf_machine : compiler.pointer_sized = 62
	elf_osabi : compiler.pointer_sized = 0
	elf_interpreter : compiler.byte_pointer = "/lib64/ld-linux-x86-64.so.2"
	elf_reloc_glob_dat : compiler.pointer_sized = 6
	format_path : compiler.byte_pointer = "{r_elf}"
	_ : compiler.pointer_sized = compiler.paste_file(format_path)
}}
x32_linux : namespace = {{
	arch_path : compiler.byte_pointer = "{r_x86}"
	_ : compiler.pointer_sized = compiler.paste_file(arch_path)
	abi_path : compiler.byte_pointer = "{r_sysv32}"
	_ : compiler.pointer_sized = compiler.paste_file(abi_path)
	os_path : compiler.byte_pointer = "{r_linux}"
	_ : compiler.pointer_sized = compiler.paste_file(os_path)
	output_path : compiler.byte_pointer = "os_x32.elf"
	elf_machine : compiler.pointer_sized = 3
	elf_osabi : compiler.pointer_sized = 0
	elf_interpreter : compiler.byte_pointer = "/lib/ld-linux.so.2"
	elf_reloc_glob_dat : compiler.pointer_sized = 6
	format_path : compiler.byte_pointer = "{r_elf}"
	_ : compiler.pointer_sized = compiler.paste_file(format_path)
}}
{bundle_ns_snippet(2, "os_dual.bundle")}
export targets : namespace = {{
	export x64 : compiler.level = compiler.levels.make(x64_linux)
	export x32 : compiler.level = compiler.levels.make(x32_linux)
	export dual : compiler.level = compiler.levels.make(bundle_ns)
	_ : compiler.level = compiler.levels.lower_to(x64, compiler.levels.builtin, x64_linux.machine.schedule)
	_ : compiler.level = compiler.levels.lower_to(x32, compiler.levels.builtin, x32_linux.machine.schedule)
	_ : compiler.level = compiler.levels.lower_to(std.level, x64, x64_linux.machine.std_schedule)
	_ : compiler.level = compiler.levels.lower_to(std.level, x32, x32_linux.machine.std_schedule)
	_ : compiler.level = compiler.levels.bundle(dual, x64, x32)
}}
""")

		(tmp / "os_live.doir").write_text("""// backends: backends_linux_dual.doir
// Live Linux `std.os` integration: `OS-Comptime`, `files.{print, open, write_all, size, seek, read_all, close, remove}`,
// `heap.{allocate, reallocate, free}`, and `threads.{create_lock, create, acquire, release, join, free_lock}`.

// `OS-Comptime`: reads the build host's page size at comptime.
host_page_size_fn_t : type = () -> std.pointer_sized
_ : type = std.types.always_comptime(host_page_size_fn_t)
host_page_size_fn : host_page_size_fn_t = {
	p : std.pointer_sized = std.os.memory.page_size()
	_ : _ = std.return(p)
}
host_page_c : std.pointer_sized = host_page_size_fn()

// Shared state passed to worker thread: `{ lock: byte_pointer, value: u32 }`.
thread_state : type = {
	lock : std.byte_pointer
	value : std.numbers.u32
}
thread_state_ptr : type = std.types.pointer(thread_state)
u32_ptr : type = std.types.pointer(std.numbers.u32)
f_lock : std.meta.entity = std.meta.entity_of(thread_state.lock)
f_value : std.meta.entity = std.meta.entity_of(thread_state.value)

worker : std.os.threads.entry_t = {
	nothing : void = void()
	st : thread_state_ptr = std.reinterpret_bits(argument)
	lk : std.byte_pointer = std.pointers.load_field(st, f_lock)
	_ : void = std.os.threads.acquire(lk)
	c_magic : std.numbers.u32 = 0x15A5
	magic : std.numbers.u32 = std.comptime_to_runtime(c_magic)
	_ : std.numbers.u32 = std.pointers.store_field(st, f_value, magic)
	_ : void = std.os.threads.release(lk)
	_ : _ = std.return(nothing)
}

fail_if_not : (status_ptr: u32_ptr, code_c: std.numbers.u32, ok: std.u1) -> void = {
	nothing : void = void()
	zero : std.numbers.u32 = 0
	zero_r : std.numbers.u32 = std.comptime_to_runtime(zero)
	cur : std.numbers.u32 = std.pointers.load(status_ptr)
	empty : std.u1 = std.is_equal(cur, zero_r)
	bad : std.u1 = std.logical_not(ok)
	set_it : std.u1 = std.logical_and(empty, bad)
	do_set : block = {
		_ : std.numbers.u32 = std.pointers.store(status_ptr, code_c)
		_ : _ = std.block_result(nothing)
	}
	no_set : block = {
		_ : _ = std.block_result(nothing)
	}
	_ : void = std.if(set_it, do_set, no_set)
	_ : _ = std.return(nothing)
}

status_cell : u32_ptr = std.stack.allocate(std.numbers.u32)
z0 : std.numbers.u32 = 0
z0_r : std.numbers.u32 = std.comptime_to_runtime(z0)
_ : std.numbers.u32 = std.pointers.store(status_cell, z0_r)

// 1. Verify comptime `page_size()` >= 4096 and matches runtime `page_size()`.
c_4096 : std.pointer_sized = 4096
r_4096 : std.pointer_sized = std.comptime_to_runtime(c_4096)
host_page_r : std.pointer_sized = std.comptime_to_runtime(host_page_c)
rt_page : std.pointer_sized = std.os.memory.page_size()
ok_p1 : std.u1 = std.is_greater_equal(host_page_r, r_4096)
ok_p2 : std.u1 = std.is_equal(host_page_r, rt_page)
ok_p : std.u1 = std.logical_and(ok_p1, ok_p2)
c_1 : std.numbers.u32 = 1
k1 : std.numbers.u32 = std.comptime_to_runtime(c_1)
_ : void = fail_if_not(status_cell, k1, ok_p)

// 2. Heap allocate + reallocate + sentinel check.
c_32 : std.pointer_sized = 32
c_128 : std.pointer_sized = 128
c_16 : std.pointer_sized = 16
r_32 : std.pointer_sized = std.comptime_to_runtime(c_32)
r_128 : std.pointer_sized = std.comptime_to_runtime(c_128)
r_16 : std.pointer_sized = std.comptime_to_runtime(c_16)
buf0 : std.byte_pointer = std.os.heap.allocate(r_32, r_16)
buf0_null : std.u1 = std.pointers.is_null(buf0)
buf0_ok : std.u1 = std.logical_not(buf0_null)
c_2 : std.numbers.u32 = 2
k2 : std.numbers.u32 = std.comptime_to_runtime(c_2)
_ : void = fail_if_not(status_cell, k2, buf0_ok)

c_mark : std.u8 = 90
r_mark : std.u8 = std.comptime_to_runtime(c_mark)
_ : std.u8 = std.pointers.store(buf0, r_mark)
buf1 : std.byte_pointer = std.os.heap.reallocate(buf0, r_128, r_16)
got_mark : std.u8 = std.pointers.load(buf1)
ok_realloc : std.u1 = std.is_equal(got_mark, r_mark)
c_3 : std.numbers.u32 = 3
k3 : std.numbers.u32 = std.comptime_to_runtime(c_3)
_ : void = fail_if_not(status_cell, k3, ok_realloc)

// 3. Files: open, write_all, size, seek, read_all, compare bytes, close, remove.
file_path_lit : std.byte_pointer = "phase15_os_probe.txt"
file_path_st : std.byte_pointer = std.static.allocate_read_only(file_path_lit)
file_path : std.byte_pointer = std.comptime_to_runtime(file_path_st)

payload_lit : std.byte_pointer = "DOIR-Phase15-OS-OK"
payload_st : std.byte_pointer = std.static.allocate_read_only(payload_lit)
payload : std.byte_pointer = std.comptime_to_runtime(payload_st)
c_18 : std.pointer_sized = 18
r_18 : std.pointer_sized = std.comptime_to_runtime(c_18)
c_18_pd : std.pointer_difference = 18
r_18_pd : std.pointer_difference = std.comptime_to_runtime(c_18_pd)

fl_rw : std.pointer_sized = std.bitwise_or(std.os.files.flags.read, std.os.files.flags.write)
fl_rwc : std.pointer_sized = std.bitwise_or(fl_rw, std.os.files.flags.create)
fl_all : std.pointer_sized = std.bitwise_or(fl_rwc, std.os.files.flags.truncate)
fl_r : std.pointer_sized = std.comptime_to_runtime(fl_all)
c_mode : std.pointer_sized = 420
r_mode : std.pointer_sized = std.comptime_to_runtime(c_mode)

fd : std.os.handle = std.os.files.open(file_path, fl_r, r_mode)
z_pd : std.pointer_difference = 0
z_pd_r : std.pointer_difference = std.comptime_to_runtime(z_pd)
ok_open : std.u1 = std.is_greater_equal(fd, z_pd_r)
c_4 : std.numbers.u32 = 4
k4 : std.numbers.u32 = std.comptime_to_runtime(c_4)
_ : void = fail_if_not(status_cell, k4, ok_open)

written : std.os.result = std.os.files.write_all(fd, payload, r_18)
ok_wr : std.u1 = std.is_equal(written, r_18_pd)
c_5 : std.numbers.u32 = 5
k5 : std.numbers.u32 = std.comptime_to_runtime(c_5)
_ : void = fail_if_not(status_cell, k5, ok_wr)

measured : std.os.result = std.os.files.size(fd)
ok_sz : std.u1 = std.is_equal(measured, r_18_pd)
c_6 : std.numbers.u32 = 6
k6 : std.numbers.u32 = std.comptime_to_runtime(c_6)
_ : void = fail_if_not(status_cell, k6, ok_sz)

orig_start : std.pointer_sized = std.comptime_to_runtime(std.os.files.origins.start)
rewound : std.os.result = std.os.files.seek(fd, z_pd_r, orig_start)
ok_sk : std.u1 = std.is_equal(rewound, z_pd_r)
c_7 : std.numbers.u32 = 7
k7 : std.numbers.u32 = std.comptime_to_runtime(c_7)
_ : void = fail_if_not(status_cell, k7, ok_sk)

nread : std.os.result = std.os.files.read_all(fd, buf1, r_18)
ok_rd : std.u1 = std.is_equal(nread, r_18_pd)
c_8 : std.numbers.u32 = 8
k8 : std.numbers.u32 = std.comptime_to_runtime(c_8)
_ : void = fail_if_not(status_cell, k8, ok_rd)

// Verify byte 0 ('D' = 68) and byte 17 ('K' = 75) read back accurately.
b_first : std.u8 = std.pointers.load(buf1)
c_17_pd : std.pointer_difference = 17
r_17_pd : std.pointer_difference = std.comptime_to_runtime(c_17_pd)
last_ptr : std.byte_pointer = std.pointers.offset(buf1, r_17_pd)
b_last : std.u8 = std.pointers.load(last_ptr)
c_D : std.u8 = 68
c_K : std.u8 = 75
ok_b0 : std.u1 = std.is_equal(b_first, std.comptime_to_runtime(c_D))
ok_b17 : std.u1 = std.is_equal(b_last, std.comptime_to_runtime(c_K))
ok_bytes : std.u1 = std.logical_and(ok_b0, ok_b17)
c_9 : std.numbers.u32 = 9
k9 : std.numbers.u32 = std.comptime_to_runtime(c_9)
_ : void = fail_if_not(status_cell, k9, ok_bytes)

closed : std.os.result = std.os.files.close(fd)
ok_cl : std.u1 = std.is_equal(closed, z_pd_r)
c_10 : std.numbers.u32 = 10
k10 : std.numbers.u32 = std.comptime_to_runtime(c_10)
_ : void = fail_if_not(status_cell, k10, ok_cl)

removed : std.os.result = std.os.files.remove(file_path)
ok_rm : std.u1 = std.is_equal(removed, z_pd_r)
c_11 : std.numbers.u32 = 11
k11 : std.numbers.u32 = std.comptime_to_runtime(c_11)
_ : void = fail_if_not(status_cell, k11, ok_rm)

_ : void = std.os.heap.free(buf1)

// 4. Threads + lock: spawn worker via `std.functions.address`, acquire/release lock, join, verify value.
st_mem : std.byte_pointer = std.os.heap.allocate(r_32, r_16)
st_ptr : thread_state_ptr = std.reinterpret_bits(st_mem)
lk : std.byte_pointer = std.os.threads.create_lock()
lk_null : std.u1 = std.pointers.is_null(lk)
lk_ok : std.u1 = std.logical_not(lk_null)
c_12 : std.numbers.u32 = 12
k12 : std.numbers.u32 = std.comptime_to_runtime(c_12)
_ : void = fail_if_not(status_cell, k12, lk_ok)

_ : std.byte_pointer = std.pointers.store_field(st_ptr, f_lock, lk)
_ : std.numbers.u32 = std.pointers.store_field(st_ptr, f_value, z0_r)

worker_fn_c : std.os.threads.entry_pointer = std.functions.address(worker)
worker_fn : std.os.threads.entry_pointer = std.comptime_to_runtime(worker_fn_c)
tid : std.os.handle = std.os.threads.create(worker_fn, st_mem)
joined : std.os.result = std.os.threads.join(tid)
ok_join : std.u1 = std.is_equal(joined, z_pd_r)
c_13 : std.numbers.u32 = 13
k13 : std.numbers.u32 = std.comptime_to_runtime(c_13)
_ : void = fail_if_not(status_cell, k13, ok_join)

_ : void = std.os.threads.acquire(lk)
got_val : std.numbers.u32 = std.pointers.load_field(st_ptr, f_value)
_ : void = std.os.threads.release(lk)
_ : void = std.os.threads.free_lock(lk)
_ : void = std.os.heap.free(st_mem)

c_exp_magic : std.numbers.u32 = 0x15A5
exp_magic : std.numbers.u32 = std.comptime_to_runtime(c_exp_magic)
ok_thr : std.u1 = std.is_equal(got_val, exp_magic)
c_14 : std.numbers.u32 = 14
k14 : std.numbers.u32 = std.comptime_to_runtime(c_14)
_ : void = fail_if_not(status_cell, k14, ok_thr)

// 5. Print banner via emulated `std.os.files.print` and exit with status.
banner_lit : std.byte_pointer = "OS_OK\\n"
banner_st : std.byte_pointer = std.static.allocate_read_only(banner_lit)
banner : std.byte_pointer = std.comptime_to_runtime(banner_st)
_ : std.os.result = std.os.files.print(banner)

final_st : std.numbers.u32 = std.pointers.load(status_cell)
exit_code : std.u8 = std.numbers.truncate(final_st)
_ : void = std.os.process.exit(exit_code)
""".replace(
			"ok_b0 : std.u1 = std.is_equal(b_first, std.comptime_to_runtime(c_D))\nok_b17 : std.u1 = std.is_equal(b_last, std.comptime_to_runtime(c_K))",
			"r_D : std.u8 = std.comptime_to_runtime(c_D)\nr_K : std.u8 = std.comptime_to_runtime(c_K)\nok_b0 : std.u1 = std.is_equal(b_first, r_D)\nok_b17 : std.u1 = std.is_equal(b_last, r_K)",
		))

		built = run_doir(["os_live.doir"], tmp, timeout=180)
		if built.returncode != 0:
			raise AssertionError(f"dual Linux std.os build failed:\n{built.stderr}\n{built.stdout}")

		slices = parse_bundle((tmp / "os_dual.bundle").read_bytes())
		if len(slices) != 2 or [s for s, _ in slices] != [0, 1]:
			raise AssertionError(f"unexpected dual OS bundle slices: {[(s, len(b)) for s, b in slices]}")
		elf64 = tmp / "os_x64.elf"
		elf32 = tmp / "os_x32.elf"
		elf64.write_bytes(slices[0][1])
		elf32.write_bytes(slices[1][1])
		check_readelf_class(elf64, "ELF64", "X86-64")
		check_readelf_class(elf32, "ELF32", "Intel 80386")

		if can_execute_linux_x64():
			elf64.chmod(elf64.stat().st_mode | stat.S_IXUSR)
			ran64 = subprocess.run([str(elf64)], cwd=str(tmp), capture_output=True, text=True, timeout=30, check=False)
			if ran64.returncode != 0 or ran64.stdout.strip() != "OS_OK":
				raise AssertionError(f"x86_64 std.os failed (exit {ran64.returncode}, stdout={ran64.stdout!r}, stderr={ran64.stderr!r})")
			if (tmp / "phase15_os_probe.txt").exists():
				raise AssertionError("x86_64 std.os did not remove temp file")

		if can_execute_linux_x32():
			elf32.chmod(elf32.stat().st_mode | stat.S_IXUSR)
			ran32 = subprocess.run([str(elf32)], cwd=str(tmp), capture_output=True, text=True, timeout=30, check=False)
			if ran32.returncode != 0 or ran32.stdout.strip() != "OS_OK":
				raise AssertionError(f"x86_32 std.os failed (exit {ran32.returncode}, stdout={ran32.stdout!r}, stderr={ran32.stderr!r})")
			if (tmp / "phase15_os_probe.txt").exists():
				raise AssertionError("x86_32 std.os did not remove temp file")

	print("std_run: os_linux_live (x86_64 + x86_32 print/file/heap/threads+lock/OS-Comptime): ok")


def test_os_freestanding_mizu() -> None:
	"""Test 3: Freestanding Mizu gets `-errors.unsupported` at runtime and host `page_size()` at comptime (`OS-Comptime`)."""
	host_page = os.sysconf("SC_PAGE_SIZE") if hasattr(os, "sysconf") else 4096

	with tempfile.TemporaryDirectory(prefix="doir_os_mizu_") as raw_tmp:
		tmp = pathlib.Path(raw_tmp)
		r_mizu = rel(ROOT / "architectures/architecture.mizu.doir", tmp)
		r_mabi = rel(ROOT / "abis/abi.mizu.doir", tmp)
		r_free = rel(ROOT / "os/os.freestanding.doir", tmp)
		r_fmizu = rel(ROOT / "formats/format.mizu.doir", tmp)

		(tmp / "backends_mizu.doir").write_text(f"""
mizu_free : namespace = {{
	arch_path : compiler.byte_pointer = "{r_mizu}"
	_ : compiler.pointer_sized = compiler.paste_file(arch_path)
	abi_path : compiler.byte_pointer = "{r_mabi}"
	_ : compiler.pointer_sized = compiler.paste_file(abi_path)
	os_path : compiler.byte_pointer = "{r_free}"
	_ : compiler.pointer_sized = compiler.paste_file(os_path)
	output_path : compiler.byte_pointer = "os_mizu.mizu"
	table_hash : alias = instructions.table_hash
	format_version : alias = instructions.format_version
	format_path : compiler.byte_pointer = "{r_fmizu}"
	_ : compiler.pointer_sized = compiler.paste_file(format_path)
}}
export targets : namespace = {{
	export mizu : compiler.level = compiler.levels.make(mizu_free)
	_ : compiler.level = compiler.levels.lower_to(mizu, compiler.levels.builtin, mizu_free.machine.schedule)
	_ : compiler.level = compiler.levels.lower_to(std.level, mizu, mizu_free.machine.std_schedule)
}}
""")

		(tmp / "os_mizu.doir").write_text("""// backends: backends_mizu.doir
// Freestanding Mizu `std.os`: `OS-Comptime` `page_size()` + runtime `OS-Unsupported`.

host_page_fn_t : type = () -> std.pointer_sized
_ : type = std.types.always_comptime(host_page_fn_t)
host_page_fn : host_page_fn_t = {
	p : std.pointer_sized = std.os.memory.page_size()
	_ : _ = std.return(p)
}
host_page_c : std.pointer_sized = host_page_fn()
host_page_r : std.pointer_sized = std.comptime_to_runtime(host_page_c)

path_lit : std.byte_pointer = "unused.txt"
path_st : std.byte_pointer = std.static.allocate_read_only(path_lit)
path_r : std.byte_pointer = std.comptime_to_runtime(path_st)
fl_r : std.pointer_sized = std.comptime_to_runtime(std.os.files.flags.read)
z_u : std.pointer_sized = 0
z_u_r : std.pointer_sized = std.comptime_to_runtime(z_u)

open_res : std.os.result = std.os.files.open(path_r, fl_r, z_u_r)
neg_unsup_c : std.os.result = std.negate(std.os.errors.unsupported)
neg_unsup_r : std.os.result = std.comptime_to_runtime(neg_unsup_c)
ok_open : std.u1 = std.is_equal(open_res, neg_unsup_r)

c_16 : std.pointer_sized = 16
r_16 : std.pointer_sized = std.comptime_to_runtime(c_16)
heap_p : std.byte_pointer = std.os.heap.allocate(r_16, r_16)
ok_heap : std.u1 = std.pointers.is_null(heap_p)

null_p : std.byte_pointer = std.pointers.null()
null_r : std.byte_pointer = std.comptime_to_runtime(null_p)
thr_res : std.os.result = std.os.threads.start(null_r, null_r)
ok_thr : std.u1 = std.is_equal(thr_res, neg_unsup_r)

ok_12 : std.u1 = std.logical_and(ok_open, ok_heap)
ok_all : std.u1 = std.logical_and(ok_12, ok_thr)
ok_num : std.pointer_sized = std.numbers.widen(ok_all)

_ : void = mizu.debug_print(host_page_r)
_ : void = mizu.debug_print(ok_num)
z8 : std.u8 = 0
z8_r : std.u8 = std.comptime_to_runtime(z8)
_ : void = std.os.process.exit(z8_r)
""")

		built = run_doir(["os_mizu.doir"], tmp, timeout=120)
		if built.returncode != 0:
			raise AssertionError(f"freestanding Mizu std.os build failed:\n{built.stderr}")
		ran = run_doir(["run", str(tmp / "os_mizu.mizu")], tmp, timeout=60)
		if ran.returncode != 0:
			raise AssertionError(f"freestanding Mizu std.os run failed:\n{ran.stderr}")
		lines = [line.strip() for line in ran.stdout.splitlines() if line.strip()]
		if len(lines) < 2 or not lines[0].startswith(f"u64 = {host_page},") or not lines[1].startswith("u64 = 1,"):
			raise AssertionError(f"freestanding Mizu std.os mismatch (expected page_size={host_page} and ok=1):\n{ran.stdout}")

	print(f"std_run: os_freestanding_mizu (OS-Comptime page_size={host_page} + OS-Unsupported): ok")


def test_os_windows_cross_compile() -> None:
	"""Test 4: Cross-compiles `std.os` over `os/os.windows.doir` + `abi.x86_64.win64.doir` + `format.pe.doir`."""
	with tempfile.TemporaryDirectory(prefix="doir_os_win_") as raw_tmp:
		tmp = pathlib.Path(raw_tmp)
		r_x86 = rel(ROOT / "architectures/architecture.x86.doir", tmp)
		r_win64 = rel(ROOT / "abis/abi.x86_64.win64.doir", tmp)
		r_win_os = rel(ROOT / "os/os.windows.doir", tmp)
		r_pe = rel(ROOT / "formats/format.pe.doir", tmp)

		(tmp / "backends_win.doir").write_text(f"""
win64_pe : namespace = {{
	arch_path : compiler.byte_pointer = "{r_x86}"
	_ : compiler.pointer_sized = compiler.paste_file(arch_path)
	abi_path : compiler.byte_pointer = "{r_win64}"
	_ : compiler.pointer_sized = compiler.paste_file(abi_path)
	os_path : compiler.byte_pointer = "{r_win_os}"
	_ : compiler.pointer_sized = compiler.paste_file(os_path)
	pe_machine : compiler.pointer_sized = 0x8664
	pe_subsystem : compiler.pointer_sized = 3
	output_path : compiler.byte_pointer = "os_win.exe"
	format_path : compiler.byte_pointer = "{r_pe}"
	_ : compiler.pointer_sized = compiler.paste_file(format_path)
}}
export targets : namespace = {{
	export win64 : compiler.level = compiler.levels.make(win64_pe)
	_ : compiler.level = compiler.levels.lower_to(win64, compiler.levels.builtin, win64_pe.machine.schedule)
	_ : compiler.level = compiler.levels.lower_to(std.level, win64, win64_pe.machine.std_schedule)
}}
""")

		(tmp / "os_win.doir").write_text("""// backends: backends_win.doir
msg_lit : std.byte_pointer = "hello win64\\n"
msg_st : std.byte_pointer = std.static.allocate_read_only(msg_lit)
msg : std.byte_pointer = std.comptime_to_runtime(msg_st)
_ : std.os.result = std.os.files.print(msg)
c_16 : std.pointer_sized = 16
r_16 : std.pointer_sized = std.comptime_to_runtime(c_16)
p : std.byte_pointer = std.os.heap.allocate(r_16, r_16)
_ : void = std.os.heap.free(p)
pg : std.pointer_sized = std.os.memory.page_size()
ok_c : std.u8 = 0
ok_r : std.u8 = std.comptime_to_runtime(ok_c)
_ : void = std.os.process.exit(ok_r)
""")

		built = run_doir(["os_win.doir"], tmp, timeout=120)
		if built.returncode != 0:
			raise AssertionError(f"Windows std.os cross-compile failed:\n{built.stderr}")
		exe = tmp / "os_win.exe"
		if not exe.exists() or exe.read_bytes()[:2] != b"MZ":
			raise AssertionError("Windows cross-compile did not produce a valid MZ PE32+ image")
		readobj = shutil.which("llvm-readobj")
		if readobj is not None:
			inspected = subprocess.run([readobj, "--coff-imports", str(exe)], capture_output=True, text=True, timeout=30, check=False)
			if inspected.returncode != 0:
				raise AssertionError(f"llvm-readobj failed on os_win.exe:\n{inspected.stderr}")
			for sym in ("kernel32.dll", "ExitProcess", "GetStdHandle", "WriteFile", "GetSystemInfo"):
				if sym not in inspected.stdout:
					raise AssertionError(f"os_win.exe missing expected import `{sym}`:\n{inspected.stdout}")

	print("std_run: os_windows_cross_compile (PE32+ std.os imports): ok")


def test_simd_and_emulated_parity() -> None:
	"""Test 5: One 3-target build verifying bit-for-bit `f16`/`bf16` and 32-bit SIMD parity across `x86_64` (SSE2), `x86_32` (software `emulated.vector` + `f16`/`bf16`), `mizu` (Mizu SIMD), and comptime."""
	with tempfile.TemporaryDirectory(prefix="doir_simd_multi_") as raw_tmp:
		tmp = pathlib.Path(raw_tmp)
		r_x86 = rel(ROOT / "architectures/architecture.x86.doir", tmp)
		r_sysv64 = rel(ROOT / "abis/abi.x86_64.sysv.doir", tmp)
		r_sysv32 = rel(ROOT / "abis/abi.x86_32.sysv.doir", tmp)
		r_linux = rel(ROOT / "os/os.linux.doir", tmp)
		r_elf = rel(ROOT / "formats/format.elf.doir", tmp)
		r_mizu = rel(ROOT / "architectures/architecture.mizu.doir", tmp)
		r_mabi = rel(ROOT / "abis/abi.mizu.doir", tmp)
		r_free = rel(ROOT / "os/os.freestanding.doir", tmp)
		r_fmizu = rel(ROOT / "formats/format.mizu.doir", tmp)

		(tmp / "backends_simd3.doir").write_text(f"""
x64_linux : namespace = {{
	arch_path : compiler.byte_pointer = "{r_x86}"
	_ : compiler.pointer_sized = compiler.paste_file(arch_path)
	abi_path : compiler.byte_pointer = "{r_sysv64}"
	_ : compiler.pointer_sized = compiler.paste_file(abi_path)
	os_path : compiler.byte_pointer = "{r_linux}"
	_ : compiler.pointer_sized = compiler.paste_file(os_path)
	output_path : compiler.byte_pointer = "simd_x64.elf"
	elf_machine : compiler.pointer_sized = 62
	elf_osabi : compiler.pointer_sized = 0
	elf_interpreter : compiler.byte_pointer = "/lib64/ld-linux-x86-64.so.2"
	elf_reloc_glob_dat : compiler.pointer_sized = 6
	format_path : compiler.byte_pointer = "{r_elf}"
	_ : compiler.pointer_sized = compiler.paste_file(format_path)
}}
x32_linux : namespace = {{
	arch_path : compiler.byte_pointer = "{r_x86}"
	_ : compiler.pointer_sized = compiler.paste_file(arch_path)
	abi_path : compiler.byte_pointer = "{r_sysv32}"
	_ : compiler.pointer_sized = compiler.paste_file(abi_path)
	os_path : compiler.byte_pointer = "{r_linux}"
	_ : compiler.pointer_sized = compiler.paste_file(os_path)
	output_path : compiler.byte_pointer = "simd_x32.elf"
	elf_machine : compiler.pointer_sized = 3
	elf_osabi : compiler.pointer_sized = 0
	elf_interpreter : compiler.byte_pointer = "/lib/ld-linux.so.2"
	elf_reloc_glob_dat : compiler.pointer_sized = 6
	format_path : compiler.byte_pointer = "{r_elf}"
	_ : compiler.pointer_sized = compiler.paste_file(format_path)
}}
mizu_free : namespace = {{
	arch_path : compiler.byte_pointer = "{r_mizu}"
	_ : compiler.pointer_sized = compiler.paste_file(arch_path)
	abi_path : compiler.byte_pointer = "{r_mabi}"
	_ : compiler.pointer_sized = compiler.paste_file(abi_path)
	os_path : compiler.byte_pointer = "{r_free}"
	_ : compiler.pointer_sized = compiler.paste_file(os_path)
	output_path : compiler.byte_pointer = "simd_mizu.mizu"
	table_hash : alias = instructions.table_hash
	format_version : alias = instructions.format_version
	format_path : compiler.byte_pointer = "{r_fmizu}"
	_ : compiler.pointer_sized = compiler.paste_file(format_path)
}}
{bundle_ns_snippet(3, "simd_three.bundle")}
export targets : namespace = {{
	export x64 : compiler.level = compiler.levels.make(x64_linux)
	export x32 : compiler.level = compiler.levels.make(x32_linux)
	export mizu : compiler.level = compiler.levels.make(mizu_free)
	export universal : compiler.level = compiler.levels.make(bundle_ns)
	_ : compiler.level = compiler.levels.lower_to(x64, compiler.levels.builtin, x64_linux.machine.schedule)
	_ : compiler.level = compiler.levels.lower_to(x32, compiler.levels.builtin, x32_linux.machine.schedule)
	_ : compiler.level = compiler.levels.lower_to(mizu, compiler.levels.builtin, mizu_free.machine.schedule)
	_ : compiler.level = compiler.levels.lower_to(std.level, x64, x64_linux.machine.std_schedule)
	_ : compiler.level = compiler.levels.lower_to(std.level, x32, x32_linux.machine.std_schedule)
	_ : compiler.level = compiler.levels.lower_to(std.level, mizu, mizu_free.machine.std_schedule)
	_ : compiler.level = compiler.levels.bundle(universal, x64, x32, mizu)
}}
""")

		(tmp / "simd_multi.doir").write_text("""// backends: backends_simd3.doir
%2 : std.pointer_sized = 2
%4 : std.pointer_sized = 4
v4u8 : type = std.types.vector(std.numbers.u8, %4)
v2i16 : type = std.types.vector(std.numbers.i16, %2)
v2u16 : type = std.types.vector(std.numbers.u16, %2)
v2f16 : type = std.types.vector(std.numbers.f16, %2)
v2bf16 : type = std.types.vector(std.numbers.bf16, %2)

mix32 : (h: std.numbers.u32, word: std.numbers.u32) -> std.numbers.u32 = {
	prime_c : std.numbers.u32 = 16777619
	prime : std.numbers.u32 = std.comptime_to_runtime(prime_c)
	x : std.numbers.u32 = std.bitwise_xor(h, word)
	out : std.numbers.u32 = std.integer.multiply(x, prime)
	_ : _ = std.return(out)
}

canon_f16 : (v: std.numbers.f16) -> std.numbers.u32 = {
	nan_c : std.numbers.u32 = 0x7E00
	nan_u : std.numbers.u32 = std.comptime_to_runtime(nan_c)
	is_n : std.u1 = std.is_not_a_number(v)
	yes_b : block = { _ : _ = std.block_result(nan_u) ; }
	no_b : block = {
		raw : std.numbers.u16 = std.reinterpret_bits(v)
		w : std.numbers.u32 = std.numbers.widen(raw)
		_ : _ = std.block_result(w)
	}
	out : std.numbers.u32 = std.if(is_n, yes_b, no_b)
	_ : _ = std.return(out)
}

canon_bf16 : (v: std.numbers.bf16) -> std.numbers.u32 = {
	nan_c : std.numbers.u32 = 0x7FC0
	nan_u : std.numbers.u32 = std.comptime_to_runtime(nan_c)
	is_n : std.u1 = std.is_not_a_number(v)
	yes_b : block = { _ : _ = std.block_result(nan_u) ; }
	no_b : block = {
		raw : std.numbers.u16 = std.reinterpret_bits(v)
		w : std.numbers.u32 = std.numbers.widen(raw)
		_ : _ = std.block_result(w)
	}
	out : std.numbers.u32 = std.if(is_n, yes_b, no_b)
	_ : _ = std.return(out)
}

run_simd32 : (seed: std.numbers.u32) -> std.numbers.u32 = {
	c0 : std.pointer_sized = 0
	c1 : std.pointer_sized = 1
	c2 : std.pointer_sized = 2
	c3 : std.pointer_sized = 3
	i0 : std.pointer_sized = std.comptime_to_runtime(c0)
	i1 : std.pointer_sized = std.comptime_to_runtime(c1)
	i2 : std.pointer_sized = std.comptime_to_runtime(c2)
	i3 : std.pointer_sized = std.comptime_to_runtime(c3)

	// 1. Scalar `f16` & `bf16` arithmetic + conversions (`standard.emulated.doir` on `x86_32`, hardware on `x86_64`/`mizu`).
	hf_a_c : std.numbers.f16 = 1.5
	hf_b_c : std.numbers.f16 = -2.25
	hf_a : std.numbers.f16 = std.comptime_to_runtime(hf_a_c)
	hf_b : std.numbers.f16 = std.comptime_to_runtime(hf_b_c)
	hf_sum : std.numbers.f16 = std.float.add(hf_a, hf_b)
	hf_mul : std.numbers.f16 = std.float.multiply(hf_a, hf_b)
	hf_div : std.numbers.f16 = std.float.divide(hf_b, hf_a)
	hf_sq_in_c : std.numbers.f16 = 2.25
	hf_sq_in : std.numbers.f16 = std.comptime_to_runtime(hf_sq_in_c)
	hf_sq : std.numbers.f16 = std.square_root(hf_sq_in)
	hf_f32 : std.numbers.f32 = std.numbers.float_convert(hf_mul)
	hf_i32 : std.numbers.i32 = std.numbers.float_convert(hf_mul)
	hf_back : std.numbers.f16 = std.numbers.float_convert(hf_f32)
	bf_a_c : std.numbers.bf16 = 3.5
	bf_b_c : std.numbers.bf16 = -1.25
	bf_a : std.numbers.bf16 = std.comptime_to_runtime(bf_a_c)
	bf_b : std.numbers.bf16 = std.comptime_to_runtime(bf_b_c)
	bf_sum : std.numbers.bf16 = std.float.add(bf_a, bf_b)
	bf_mul : std.numbers.bf16 = std.float.multiply(bf_a, bf_b)
	bf_div : std.numbers.bf16 = std.float.divide(bf_a, bf_b)

	// 2. 32-bit `vec4<u8>` shuffle, arithmetic, shift, and bitmask.
	u10_c : std.numbers.u8 = 10
	u20_c : std.numbers.u8 = 20
	u30_c : std.numbers.u8 = 30
	u40_c : std.numbers.u8 = 40
	u3_c : std.numbers.u8 = 3
	u9_c : std.numbers.u8 = 9
	u0_c : std.numbers.u8 = 0
	u1_c : std.numbers.u8 = 1
	u10 : std.numbers.u8 = std.comptime_to_runtime(u10_c)
	u20 : std.numbers.u8 = std.comptime_to_runtime(u20_c)
	u30 : std.numbers.u8 = std.comptime_to_runtime(u30_c)
	u40 : std.numbers.u8 = std.comptime_to_runtime(u40_c)
	u3 : std.numbers.u8 = std.comptime_to_runtime(u3_c)
	u9 : std.numbers.u8 = std.comptime_to_runtime(u9_c)
	u0 : std.numbers.u8 = std.comptime_to_runtime(u0_c)
	u1 : std.numbers.u8 = std.comptime_to_runtime(u1_c)
	b0 : v4u8 = std.vector.splat(u10)
	b1 : v4u8 = std.vector.insert_lane(b0, u20, i1)
	b2 : v4u8 = std.vector.insert_lane(b1, u30, i2)
	b3 : v4u8 = std.vector.insert_lane(b2, u40, i3)
	ix0 : v4u8 = std.vector.splat(u3)
	ix1 : v4u8 = std.vector.insert_lane(ix0, u1, i1)
	ix2 : v4u8 = std.vector.insert_lane(ix1, u9, i2)
	ix3 : v4u8 = std.vector.insert_lane(ix2, u0, i3)
	shuf : v4u8 = std.vector.shuffle_bytes(b3, ix3)
	shuf_u32 : std.numbers.u32 = std.reinterpret_bits(shuf)
	b_add : v4u8 = std.vector.add(b3, shuf)
	b_add_u32 : std.numbers.u32 = std.reinterpret_bits(b_add)

	// 3. 32-bit `vec2<i16>` signed division (including `/0 -> 0` and `MIN/-1 -> MIN`), shift, compare, bitmask, select.
	im1_c : std.numbers.i16 = -1
	im32768_c : std.numbers.i16 = -32768
	i7_c : std.numbers.i16 = 7
	i0_16_c : std.numbers.i16 = 0
	im1 : std.numbers.i16 = std.comptime_to_runtime(im1_c)
	im32768 : std.numbers.i16 = std.comptime_to_runtime(im32768_c)
	i7 : std.numbers.i16 = std.comptime_to_runtime(i7_c)
	i0_16 : std.numbers.i16 = std.comptime_to_runtime(i0_16_c)
	vi0 : v2i16 = std.vector.splat(im32768)
	vi1 : v2i16 = std.vector.insert_lane(vi0, i7, i1)
	vd0 : v2i16 = std.vector.splat(im1)
	vd1 : v2i16 = std.vector.insert_lane(vd0, i0_16, i1)
	vq : v2i16 = std.vector.divide(vi1, vd1)
	vq_u32 : std.numbers.u32 = std.reinterpret_bits(vq)
	vcmp : v2u16 = std.vector.is_less(vi1, vd1)
	vbm_p : std.pointer_sized = std.vector.lane_bitmask(vcmp)
	vbm : std.numbers.u32 = std.numbers.truncate(vbm_p)
	vcmp_i : v2i16 = std.reinterpret_bits(vcmp)
	vsel : v2i16 = std.vector.select_bits(vcmp_i, vi1, vd1)
	vsel_u32 : std.numbers.u32 = std.reinterpret_bits(vsel)

	// 4. 32-bit `vec2<f16>` & `vec2<bf16>` add, fma, sqrt, convert_lanes.
	vf0 : v2f16 = std.vector.splat(hf_a)
	vf1 : v2f16 = std.vector.insert_lane(vf0, hf_b, i1)
	vf2 : v2f16 = std.vector.splat(hf_sq_in)
	vf_fma : v2f16 = std.vector.fused_multiply_add(vf2, vf1, vf0)
	vf_e0 : std.numbers.f16 = std.vector.extract_lane(vf_fma, i0)
	vf_e1 : std.numbers.f16 = std.vector.extract_lane(vf_fma, i1)
	vbf0 : v2bf16 = std.vector.splat(bf_a)
	vbf1 : v2bf16 = std.vector.insert_lane(vbf0, bf_b, i1)
	vbf_sum : v2bf16 = std.vector.add(vbf0, vbf1)
	vbf_e0 : std.numbers.bf16 = std.vector.extract_lane(vbf_sum, i0)
	vbf_e1 : std.numbers.bf16 = std.vector.extract_lane(vbf_sum, i1)
	vconv : v2i16 = std.vector.convert_lanes(vf_fma)
	vconv_u32 : std.numbers.u32 = std.reinterpret_bits(vconv)

	// Digest everything into one `u32`.
	w0 : std.numbers.u32 = canon_f16(hf_sum)
	w1 : std.numbers.u32 = canon_f16(hf_mul)
	w2 : std.numbers.u32 = canon_f16(hf_div)
	w3 : std.numbers.u32 = canon_f16(hf_sq)
	w4 : std.numbers.u32 = canon_f16(hf_back)
	w5 : std.numbers.u32 = std.reinterpret_bits(hf_i32)
	w6 : std.numbers.u32 = canon_bf16(bf_sum)
	w7 : std.numbers.u32 = canon_bf16(bf_mul)
	w8 : std.numbers.u32 = canon_bf16(bf_div)
	w9 : std.numbers.u32 = canon_f16(vf_e0)
	w10 : std.numbers.u32 = canon_f16(vf_e1)
	w11 : std.numbers.u32 = canon_bf16(vbf_e0)
	w12 : std.numbers.u32 = canon_bf16(vbf_e1)
	h0 : std.numbers.u32 = mix32(seed, w0)
	h1 : std.numbers.u32 = mix32(h0, w1)
	h2 : std.numbers.u32 = mix32(h1, w2)
	h3 : std.numbers.u32 = mix32(h2, w3)
	h4 : std.numbers.u32 = mix32(h3, w4)
	h5 : std.numbers.u32 = mix32(h4, w5)
	h6 : std.numbers.u32 = mix32(h5, w6)
	h7 : std.numbers.u32 = mix32(h6, w7)
	h8 : std.numbers.u32 = mix32(h7, w8)
	h9 : std.numbers.u32 = mix32(h8, shuf_u32)
	h10 : std.numbers.u32 = mix32(h9, b_add_u32)
	h11 : std.numbers.u32 = mix32(h10, vq_u32)
	h12 : std.numbers.u32 = mix32(h11, vbm)
	h13 : std.numbers.u32 = mix32(h12, vsel_u32)
	h14 : std.numbers.u32 = mix32(h13, w9)
	h15 : std.numbers.u32 = mix32(h14, w10)
	h16 : std.numbers.u32 = mix32(h15, w11)
	h17 : std.numbers.u32 = mix32(h16, w12)
	h18 : std.numbers.u32 = mix32(h17, vconv_u32)
	_ : _ = std.return(h18)
}

seed_c : std.numbers.u32 = 2166136261
seed_rt : std.numbers.u32 = std.comptime_to_runtime(seed_c)
ct_dig_c : std.numbers.u32 = run_simd32(seed_c)
ct_dig : std.numbers.u32 = std.comptime_to_runtime(ct_dig_c)
rt_dig : std.numbers.u32 = run_simd32(seed_rt)
eq_ok : std.u1 = std.integer.is_equal(rt_dig, ct_dig)
c42 : std.u8 = 42
c1 : std.u8 = 1
r42 : std.u8 = std.comptime_to_runtime(c42)
r1 : std.u8 = std.comptime_to_runtime(c1)
ok_blk : block = {
	_ : void = std.os.process.exit(r42)
	_ : _ = std.block_result(r42)
}
bad_blk : block = {
	_ : void = std.os.process.exit(r1)
	z0_c : std.numbers.u32 = 0
	z1_c : std.numbers.u32 = 1
	z0 : std.numbers.u32 = std.comptime_to_runtime(z0_c)
	z1 : std.numbers.u32 = std.comptime_to_runtime(z1_c)
	_ : std.numbers.u32 = std.integer.divide(z1, z0)
	_ : _ = std.block_result(r1)
}
_ : std.u8 = std.if(eq_ok, ok_blk, bad_blk)
_ : _ = std.halt()
""")

		built = run_doir(["simd_multi.doir"], tmp, timeout=240)
		if built.returncode != 0:
			raise AssertionError(f"3-target SIMD/emulated parity build failed:\n{built.stderr}\n{built.stdout}")
		slices = parse_bundle((tmp / "simd_three.bundle").read_bytes())
		if len(slices) != 3:
			raise AssertionError(f"expected 3 SIMD bundle slices, got {len(slices)}")

		x64_elf = tmp / "out_simd_x64.elf"
		x32_elf = tmp / "out_simd_x32.elf"
		mizu_bin = tmp / "out_simd_mizu.mizu"
		x64_elf.write_bytes(slices[0][1])
		x32_elf.write_bytes(slices[1][1])
		mizu_bin.write_bytes(slices[2][1])
		check_readelf_class(x64_elf, "ELF64", "X86-64")
		check_readelf_class(x32_elf, "ELF32", "Intel 80386")

		if can_execute_linux_x64():
			x64_elf.chmod(x64_elf.stat().st_mode | stat.S_IXUSR)
			ran64 = subprocess.run([str(x64_elf)], capture_output=True, text=True, timeout=30, check=False)
			if ran64.returncode != 42:
				raise AssertionError(f"simd_x64 parity mismatch: exit={ran64.returncode}, stderr={ran64.stderr!r}")

		if can_execute_linux_x32():
			x32_elf.chmod(x32_elf.stat().st_mode | stat.S_IXUSR)
			ran32 = subprocess.run([str(x32_elf)], capture_output=True, text=True, timeout=30, check=False)
			if ran32.returncode != 42:
				raise AssertionError(f"simd_x32 emulated parity mismatch: exit={ran32.returncode}, stderr={ran32.stderr!r}")

		ran_mizu = run_doir(["run", str(mizu_bin)], tmp, timeout=60)
		if ran_mizu.returncode != 0:
			raise AssertionError(f"simd_mizu run failed (exit {ran_mizu.returncode}):\n{ran_mizu.stderr}")

	print("std_run: simd_and_emulated_parity (x86_64 SSE2 + x86_32 emulated + mizu SIMD == comptime): ok")


def main() -> int:
	if not BIN_DOIR.exists():
		print(f"std_run: {BIN_DOIR} is missing; build it with `dub build --config=doir --compiler=ldc2`", file=sys.stderr)
		return 1
	test_multi_target_standard()
	test_os_linux_live()
	test_os_freestanding_mizu()
	test_os_windows_cross_compile()
	test_simd_and_emulated_parity()
	print("std_run: all 5 Phase 15/15.5 std, std.os, and SIMD/emulated parity suites passed.")
	return 0


if __name__ == "__main__":
	sys.exit(main())
