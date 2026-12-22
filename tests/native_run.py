"""Builds and verifies native x86-64 ELF, Intel HEX, flat, and `O-Format` programs in `tests/native/` (`roadmap.md` Phase 9).

	uv run tests/native_run.py    # exits 1 on any failure

Every build runs on any host via `bin/doir`; `readelf -a` and `objcopy` checks run when binutils are on `PATH`, and Linux x86-64 dynamic ELF binaries execute natively on Linux x86-64 hosts.
"""

import os
import pathlib
import platform
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
NATIVE_DIR = ROOT / "tests" / "native"
DOIR = ROOT / "bin" / ("doir.exe" if os.name == "nt" else "doir")


def can_execute_linux_x64():
	"""Whether this host can directly execute Linux x86-64 ELF64 binaries."""
	return sys.platform == "linux" and platform.machine() in ("x86_64", "AMD64")


def build_program(source_path, out_dir):
	"""Runs `bin/doir` on `source_path` with `out_dir` as working directory."""
	return subprocess.run([str(DOIR), str(source_path)], cwd=out_dir, capture_output=True, text=True, timeout=120)


def check_readelf(binary_path, expect_dynamic, required_symbols=(), expect_tls=False):
	"""Runs `readelf -a` when available and checks dynamic/freestanding ELF invariants."""
	readelf = shutil.which("readelf")
	if readelf is None:
		return []
	ran = subprocess.run([readelf, "-a", str(binary_path)], capture_output=True, text=True, timeout=30)
	if ran.returncode != 0:
		return [f"{binary_path.name}: `readelf -a` failed (exit {ran.returncode}): {ran.stderr.strip()}"]
	if ran.stderr.strip():
		return [f"{binary_path.name}: `readelf -a` reported warnings: {ran.stderr.strip()}"]
	text = ran.stdout
	problems = []
	if "ELF64" not in text or "X86-64" not in text:
		problems.append(f"{binary_path.name}: `readelf -a` did not report ELF64 X86-64")
	if expect_dynamic:
		if "INTERP" not in text:
			problems.append(f"{binary_path.name}: dynamic ELF is missing `PT_INTERP`")
		if "DYNAMIC" not in text or "Shared library: [libc.so.6]" not in text:
			problems.append(f"{binary_path.name}: dynamic ELF is missing `DT_NEEDED` for `libc.so.6`")
		if "R_X86_64_GLOB_DAT" not in text:
			problems.append(f"{binary_path.name}: dynamic ELF is missing `R_X86_64_GLOB_DAT` relocations")
		for symbol in required_symbols:
			if f"R_X86_64_GLOB_DAT" not in text or f" {symbol} + 0" not in text:
				problems.append(f"{binary_path.name}: dynamic ELF is missing relocation for `{symbol}`")
	else:
		if "INTERP" in text:
			problems.append(f"{binary_path.name}: freestanding ELF unexpectedly contains `PT_INTERP`")
		if "There is no dynamic section in this file." not in text:
			problems.append(f"{binary_path.name}: freestanding ELF unexpectedly contains a dynamic section")
	if expect_tls:
		if "  TLS " not in text:
			problems.append(f"{binary_path.name}: ELF is missing `PT_TLS` program header")
		if ".tdata" not in text or ".tbss" not in text:
			problems.append(f"{binary_path.name}: ELF is missing `.tdata`/`.tbss` TLS sections")
	return problems


def host_cpu_flags():
	"""Returns the set of x86 CPU feature flags reported by Linux `/proc/cpuinfo`, or empty set elsewhere."""
	cpuinfo = pathlib.Path("/proc/cpuinfo")
	if not cpuinfo.exists():
		return set()
	for line in cpuinfo.read_text(encoding="ascii", errors="ignore").splitlines():
		if line.startswith("flags"):
			parts = line.split(":", 1)
			if len(parts) == 2:
				return set(parts[1].split())
	return set()


def check_disasm_opcodes(binary_path, required_opcodes=(), forbidden_opcodes=()):
	"""Runs `objdump -d` when available and verifies emitted/absent SIMD instruction mnemonics."""
	objdump = shutil.which("objdump")
	if objdump is None or (not required_opcodes and not forbidden_opcodes):
		return []
	ran = subprocess.run([objdump, "-d", str(binary_path)], capture_output=True, text=True, timeout=60)
	if ran.returncode != 0:
		return [f"{binary_path.name}: `objdump -d` failed (exit {ran.returncode}): {ran.stderr.strip()}"]
	tokens = set(ran.stdout.split())
	problems = []
	for op in required_opcodes:
		if op not in tokens:
			problems.append(f"{binary_path.name}: expected extended SIMD opcode `{op}` in disassembly")
	for op in forbidden_opcodes:
		if op in tokens:
			problems.append(f"{binary_path.name}: baseline SSE2 binary unexpectedly emitted `{op}`")
	return problems


def check_linux_elf(name, expected_stdout, expected_code, required_symbols, required_opcodes=(), forbidden_opcodes=(), required_cpu_flags=(), expect_tls=False):
	"""Builds, inspects with `readelf`/`objdump`, and runs one Linux x86-64 dynamic ELF test program."""
	source = NATIVE_DIR / name
	with tempfile.TemporaryDirectory() as directory:
		built = build_program(source, directory)
		if built.returncode != 0:
			return [f"{name}: build failed (exit {built.returncode}): {built.stderr.strip()}"]
		binary = pathlib.Path(directory) / "program"
		if not binary.exists():
			return [f"{name}: build produced no `program` ELF artifact"]
		raw = binary.read_bytes()
		if raw[:4] != b"\x7fELF":
			return [f"{name}: output does not start with ELF magic"]
		problems = check_readelf(binary, expect_dynamic=True, required_symbols=required_symbols, expect_tls=expect_tls)
		if problems:
			return problems
		problems = check_disasm_opcodes(binary, required_opcodes=required_opcodes, forbidden_opcodes=forbidden_opcodes)
		if problems:
			return problems
		can_run = can_execute_linux_x64() and (not required_cpu_flags or set(required_cpu_flags).issubset(host_cpu_flags()))
		if can_run:
			os.chmod(binary, 0o755)
			ran = subprocess.run([str(binary)], capture_output=True, text=True, timeout=30)
			if ran.stdout != expected_stdout:
				problems.append(f"{name}: stdout was {ran.stdout!r}, expected {expected_stdout!r}")
			if ran.returncode != expected_code:
				problems.append(f"{name}: exit code was {ran.returncode}, expected {expected_code}")
		return problems


def check_freestanding_elf():
	"""Builds a freestanding x86-64 ELF64 binary and verifies it has no `PT_INTERP` or `PT_DYNAMIC`."""
	source = NATIVE_DIR / "freestanding_elf.doir"
	with tempfile.TemporaryDirectory() as directory:
		built = build_program(source, directory)
		if built.returncode != 0:
			return [f"freestanding_elf.doir: build failed (exit {built.returncode}): {built.stderr.strip()}"]
		binary = pathlib.Path(directory) / "program.elf"
		if not binary.exists():
			return ["freestanding_elf.doir: build produced no `program.elf` artifact"]
		if binary.read_bytes()[:4] != b"\x7fELF":
			return ["freestanding_elf.doir: output does not start with ELF magic"]
		return check_readelf(binary, expect_dynamic=False)


def check_hex_flat_parity():
	"""Verifies freestanding Intel HEX read back through `objcopy -I ihex -O binary` matches the flat image byte-for-byte."""
	hex_src = NATIVE_DIR / "freestanding_hex.doir"
	flat_src = NATIVE_DIR / "freestanding_flat.doir"
	with tempfile.TemporaryDirectory() as directory:
		built_hex = build_program(hex_src, directory)
		if built_hex.returncode != 0:
			return [f"freestanding_hex.doir: build failed (exit {built_hex.returncode}): {built_hex.stderr.strip()}"]
		built_flat = build_program(flat_src, directory)
		if built_flat.returncode != 0:
			return [f"freestanding_flat.doir: build failed (exit {built_flat.returncode}): {built_flat.stderr.strip()}"]
		hex_path = pathlib.Path(directory) / "program.hex"
		flat_path = pathlib.Path(directory) / "program.bin"
		if not hex_path.exists() or not flat_path.exists():
			return ["hex/flat parity: missing output artifact"]
		lines = [line.strip() for line in hex_path.read_text(encoding="ascii").splitlines() if line.strip()]
		if not lines or lines[-1] != ":00000001FF":
			return ["freestanding_hex.doir: Intel HEX output does not end with EOF record `:00000001FF`"]
		objcopy = shutil.which("objcopy")
		if objcopy is None:
			return []
		decoded_path = pathlib.Path(directory) / "decoded.bin"
		conv = subprocess.run([objcopy, "-I", "ihex", "-O", "binary", str(hex_path), str(decoded_path)], capture_output=True, text=True, timeout=30)
		if conv.returncode != 0:
			return [f"hex/flat parity: `objcopy` failed (exit {conv.returncode}): {conv.stderr.strip()}"]
		if decoded_path.read_bytes() != flat_path.read_bytes():
			return ["hex/flat parity: `objcopy -I ihex -O binary` output differs from `format.flat.doir`"]
		return []


def check_sysv_abi():
	"""Builds `sysv_abi.doir`, compiles `sysv_abi_helper.c` into `libsysv_abi_test.so`, and verifies full System V AMD64 aggregate & C variadic ABI parity."""
	source = NATIVE_DIR / "sysv_abi.doir"
	helper_c = NATIVE_DIR / "sysv_abi_helper.c"
	with tempfile.TemporaryDirectory() as directory:
		built = build_program(source, directory)
		if built.returncode != 0:
			return [f"sysv_abi.doir: build failed (exit {built.returncode}): {built.stderr.strip()}"]
		binary = pathlib.Path(directory) / "program"
		if not binary.exists():
			return ["sysv_abi.doir: build produced no `program` ELF artifact"]
		problems = check_readelf(binary, expect_dynamic=True, required_symbols=("c_add_int8", "c_add_big24", "snprintf", "write", "exit"))
		if problems:
			return problems
		cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
		if can_execute_linux_x64() and cc is not None:
			so_path = pathlib.Path(directory) / "libsysv_abi_test.so"
			compiled = subprocess.run([cc, "-shared", "-fPIC", "-O2", str(helper_c), "-o", str(so_path)], capture_output=True, text=True, timeout=30)
			if compiled.returncode != 0:
				return [f"sysv_abi.doir: failed to compile `sysv_abi_helper.c`: {compiled.stderr.strip()}"]
			os.chmod(binary, 0o755)
			env = os.environ.copy()
			existing_ld = env.get("LD_LIBRARY_PATH", "")
			env["LD_LIBRARY_PATH"] = f"{directory}:{existing_ld}" if existing_ld else directory
			ran = subprocess.run([str(binary)], env=env, capture_output=True, text=True, timeout=30)
			if ran.stdout != "sysv_abi ok\n":
				problems.append(f"sysv_abi.doir: stdout was {ran.stdout!r}, expected 'sysv_abi ok\\n'")
			if ran.returncode != 0:
				problems.append(f"sysv_abi.doir: exit code was {ran.returncode}, expected 0")
		return problems


def check_phase0a_regressions():
	"""Builds and executes `phase0a_regressions.doir` against `libphase0a_test.so`, verifying widening, `f32`/`f64`->`u64`, float atomics, `eb1==cls_none`, `>512B` structs, `_Alignas(32)` stack args, dirty narrow param normalization, and standalone `.fini_array` execution."""
	source = NATIVE_DIR / "phase0a_regressions.doir"
	helper_c = NATIVE_DIR / "phase0a_regressions_helper.c"
	with tempfile.TemporaryDirectory() as directory:
		built = build_program(source, directory)
		if built.returncode != 0:
			return [f"phase0a_regressions.doir: build failed (exit {built.returncode}): {built.stderr.strip()}"]
		binary = pathlib.Path(directory) / "program"
		if not binary.exists():
			return ["phase0a_regressions.doir: build produced no `program` ELF artifact"]
		problems = check_readelf(binary, expect_dynamic=True, required_symbols=("c_bump_pad16", "c_sum_big640", "c_check_aligned32", "c_call_dirty_narrow", "__cxa_atexit", "write", "exit"))
		if problems:
			return problems
		cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
		if can_execute_linux_x64() and cc is not None:
			so_path = pathlib.Path(directory) / "libphase0a_test.so"
			compiled = subprocess.run([cc, "-shared", "-fPIC", "-O2", str(helper_c), "-o", str(so_path)], capture_output=True, text=True, timeout=30)
			if compiled.returncode != 0:
				return [f"phase0a_regressions.doir: failed to compile `phase0a_regressions_helper.c`: {compiled.stderr.strip()}"]
			os.chmod(binary, 0o755)
			env = os.environ.copy()
			existing_ld = env.get("LD_LIBRARY_PATH", "")
			env["LD_LIBRARY_PATH"] = f"{directory}:{existing_ld}" if existing_ld else directory
			ran = subprocess.run([str(binary)], env=env, capture_output=True, text=True, timeout=30)
			if ran.stdout != "phase0a ok\nfini_ran\n":
				problems.append(f"phase0a_regressions.doir: stdout was {ran.stdout!r}, expected 'phase0a ok\\nfini_ran\\n'")
			if ran.returncode != 0:
				problems.append(f"phase0a_regressions.doir: exit code was {ran.returncode}, expected 0")
		return problems


def check_reject_linux_flat():
	"""Verifies Linux paired with `format.flat.doir` is rejected under `O-Format`."""
	source = NATIVE_DIR / "reject_linux_flat.doir"
	with tempfile.TemporaryDirectory() as directory:
		built = build_program(source, directory)
		if built.returncode == 0:
			return ["reject_linux_flat.doir: build unexpectedly succeeded; expected `O-Format` rejection"]
		output = built.stdout + built.stderr
		if "O-Format:" not in output:
			return [f"reject_linux_flat.doir: expected `O-Format:` diagnostic, got:\n{output.strip()}"]
		return []


def check_build_script_and_linking():
	"""Builds `build_script.doir` (`O-Build`) producing PIE executable, `.so`, `.o`, and `.bin.doir`, then verifies mixed-C `--gc-sections`, weak override, COMDAT, hidden visibility, symbol versioning, and `dlopen`/`dlsym`."""
	source = NATIVE_DIR / "build_script.doir"
	with tempfile.TemporaryDirectory() as directory:
		built = build_program(source, directory)
		if built.returncode != 0:
			return [f"build_script.doir: build failed (exit {built.returncode}): {built.stderr.strip()}"]
		app_path = pathlib.Path(directory) / "built_app"
		so_path = pathlib.Path(directory) / "libdoir_build_test.so"
		obj_path = pathlib.Path(directory) / "doir_build_lib.o"
		mod_path = pathlib.Path(directory) / "doir_build_lib.bin.doir"
		for artifact in (app_path, so_path, obj_path, mod_path):
			if not artifact.exists():
				return [f"build_script.doir: missing expected artifact `{artifact.name}`"]
		if mod_path.read_bytes()[:8] != b"DOIM\x08\x00\x00\x00":
			return ["build_script.doir: `.bin.doir` module header does not match `DOIM` format version 8"]
		human_out = pathlib.Path(directory) / "humanized.doir"
		ran_hum = subprocess.run([str(DOIR), "--humanize", "-o", str(human_out), str(mod_path)], capture_output=True, text=True, timeout=60)
		if ran_hum.returncode != 0 or not human_out.exists():
			return [f"build_script.doir: `doir --humanize -o` failed (exit {ran_hum.returncode}): {ran_hum.stderr.strip()}"]
		hum_text = human_out.read_text(encoding="utf-8")
		if "export used_add" not in hum_text or "std.integer.add" not in hum_text:
			return [f"build_script.doir: `--humanize` output missing expected hydrated body:\n{hum_text}"]
		ran_iface = subprocess.run([str(DOIR), "--humanize", "--interface-only", str(mod_path)], capture_output=True, text=True, timeout=60)
		if ran_iface.returncode != 0 or "export used_add" not in ran_iface.stdout or "std.integer.add" in ran_iface.stdout:
			return [f"build_script.doir: `--humanize --interface-only` gave unexpected output (exit {ran_iface.returncode}):\n{ran_iface.stdout}"]
		problems = check_readelf(app_path, expect_dynamic=True, required_symbols=("write", "exit"))
		if problems:
			return problems
		readelf = shutil.which("readelf")
		if readelf is not None:
			for target_bin, expected_tokens in (
				(app_path, ("DYN", "PIE", "INIT_ARRAY")),
				(obj_path, ("REL", ".text.used_add", ".text.unused_dead_fn", "GROUP", "COMDAT", ".init_array", ".fini_array", "WEAK", "HIDDEN")),
				(so_path, ("DYN", ".gnu.version", ".gnu.version_d", "DOIR_1.0", "INIT_ARRAY", "FINI_ARRAY", "used_add", "versioned_api")),
			):
				ran = subprocess.run([readelf, "-W", "-a", str(target_bin)], capture_output=True, text=True, timeout=30)
				if ran.returncode != 0 or ran.stderr.strip():
					return [f"build_script.doir: `readelf -a {target_bin.name}` failed: {ran.stderr.strip()}"]
				for token in expected_tokens:
					if token not in ran.stdout:
						return [f"build_script.doir: `readelf -a {target_bin.name}` missing expected token `{token}`"]
		cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
		nm = shutil.which("nm")
		if can_execute_linux_x64():
			os.chmod(app_path, 0o755)
			ran_app = subprocess.run([str(app_path)], capture_output=True, text=True, timeout=30)
			if ran_app.stdout != "build_app ok\n" or ran_app.returncode != 0:
				return [f"build_script.doir: `built_app` returned {ran_app.returncode}, stdout={ran_app.stdout!r}"]
			if cc is not None:
				mixed_bin = pathlib.Path(directory) / "mixed_app"
				linked = subprocess.run([cc, "-O2", "-Wl,--gc-sections", str(NATIVE_DIR / "mixed_link_main.c"), str(obj_path), "-o", str(mixed_bin)], capture_output=True, text=True, timeout=30)
				if linked.returncode != 0:
					return [f"build_script.doir: mixed-C link failed: {linked.stderr.strip()}"]
				ran_mixed = subprocess.run([str(mixed_bin)], capture_output=True, text=True, timeout=30)
				if ran_mixed.stdout != "mixed_link ok\n" or ran_mixed.returncode != 0:
					return [f"build_script.doir: `mixed_app` returned {ran_mixed.returncode}, stdout={ran_mixed.stdout!r}, stderr={ran_mixed.stderr!r}"]
				if nm is not None:
					syms = subprocess.run([nm, str(mixed_bin)], capture_output=True, text=True, timeout=30)
					if "unused_dead_fn" in syms.stdout:
						return ["build_script.doir: `unused_dead_fn` was not dead-stripped by `--gc-sections`"]
				dl_bin = pathlib.Path(directory) / "dlopen_app"
				comp_dl = subprocess.run([cc, "-O2", str(NATIVE_DIR / "dlopen_so_main.c"), "-ldl", "-o", str(dl_bin)], capture_output=True, text=True, timeout=30)
				if comp_dl.returncode != 0:
					return [f"build_script.doir: compiling `dlopen_so_main.c` failed: {comp_dl.stderr.strip()}"]
				ran_dl = subprocess.run([str(dl_bin), str(so_path)], capture_output=True, text=True, timeout=30)
				if ran_dl.stdout != "dlopen_so ok\n" or ran_dl.returncode != 0:
					return [f"build_script.doir: `dlopen_app` returned {ran_dl.returncode}, stdout={ran_dl.stdout!r}, stderr={ran_dl.stderr!r}"]
		return []


def check_build_script_optimize():
	"""Builds `build_script_opt.doir` importing `std/optimize.doir` (`optimize.pipelines.basic`) and runs the resulting PIE binary."""
	source = NATIVE_DIR / "build_script_opt.doir"
	with tempfile.TemporaryDirectory() as directory:
		built = build_program(source, directory)
		if built.returncode != 0:
			return [f"build_script_opt.doir: build failed (exit {built.returncode}): {built.stderr.strip()}"]
		app_path = pathlib.Path(directory) / "built_opt_app"
		if not app_path.exists():
			return ["build_script_opt.doir: missing expected artifact `built_opt_app`"]
		problems = check_readelf(app_path, expect_dynamic=True, required_symbols=("write", "exit"))
		if problems:
			return problems
		if can_execute_linux_x64():
			os.chmod(app_path, 0o755)
			ran = subprocess.run([str(app_path)], capture_output=True, text=True, timeout=30)
			if ran.stdout != "build_app ok\n" or ran.returncode != 0:
				return [f"build_script_opt.doir: `built_opt_app` returned {ran.returncode}, stdout={ran.stdout!r}"]
		return []


def check_higher_half_elf():
	"""Verifies custom freestanding bare-metal section placement at `0xffffffff80100000` (`O-Linker`)."""
	source = NATIVE_DIR / "higher_half_elf.doir"
	with tempfile.TemporaryDirectory() as directory:
		built = build_program(source, directory)
		if built.returncode != 0:
			return [f"higher_half_elf.doir: build failed (exit {built.returncode}): {built.stderr.strip()}"]
		binary = pathlib.Path(directory) / "kernel.elf"
		if not binary.exists():
			return ["higher_half_elf.doir: missing `kernel.elf` artifact"]
		problems = check_readelf(binary, expect_dynamic=False)
		if problems:
			return problems
		readelf = shutil.which("readelf")
		if readelf is not None:
			ran = subprocess.run([readelf, "-S", "-l", str(binary)], capture_output=True, text=True, timeout=30)
			if "ffffffff80100000" not in ran.stdout.lower():
				return ["higher_half_elf.doir: `.text` / entry was not placed at `0xffffffff80100000`"]
		return []


def check_dwarf_debug():
	"""Builds `dwarf_debug.doir` with `format.elf_dwarf.doir` and verifies `.eh_frame`, `llvm-dwarfdump --verify`, and `gdb -batch`."""
	source = NATIVE_DIR / "dwarf_debug.doir"
	lines = source.read_text(encoding="utf-8").splitlines()
	bp_entry_line = next(i + 1 for i, text in enumerate(lines) if "sum_ab : i64 =" in text)
	bp_ret_line = next(i + 1 for i, text in enumerate(lines) if "std.return(final_val)" in text)
	with tempfile.TemporaryDirectory() as directory:
		built = build_program(source, directory)
		if built.returncode != 0:
			return [f"dwarf_debug.doir: build failed (exit {built.returncode}): {built.stderr.strip()}"]
		binary = pathlib.Path(directory) / "program"
		if not binary.exists():
			return ["dwarf_debug.doir: missing expected `program` artifact"]
		problems = check_readelf(binary, expect_dynamic=True, required_symbols=("write", "exit"))
		if problems:
			return problems
		dwarfdump = shutil.which("llvm-dwarfdump")
		if dwarfdump is not None:
			verified = subprocess.run([dwarfdump, "--verify", str(binary)], capture_output=True, text=True, timeout=30)
			if verified.returncode != 0 or "No errors." not in verified.stdout:
				return [f"dwarf_debug.doir: `llvm-dwarfdump --verify` failed (exit {verified.returncode}): {verified.stdout.strip()} {verified.stderr.strip()}"]
			eh = subprocess.run([dwarfdump, "--eh-frame", str(binary)], capture_output=True, text=True, timeout=30)
			if eh.returncode != 0:
				return [f"dwarf_debug.doir: `llvm-dwarfdump --eh-frame` failed: {eh.stderr.strip()}"]
			for token in ('Augmentation:          "zR"', 'Augmentation:          "zPR"', "Personality Address:", "FDE cie="):
				if token not in eh.stdout:
					return [f"dwarf_debug.doir: `llvm-dwarfdump --eh-frame` missing `{token}`:\n{eh.stdout}"]
		if can_execute_linux_x64():
			os.chmod(binary, 0o755)
			ran = subprocess.run([str(binary)], capture_output=True, text=True, timeout=30)
			if ran.stdout != "dwarf ok\n" or ran.returncode != 0:
				return [f"dwarf_debug.doir: native execution failed (exit {ran.returncode}, stdout={ran.stdout!r})"]
			gdb = shutil.which("gdb")
			if gdb is not None:
				gdb_cmd = [
					gdb, "-nx", "-batch",
					"-ex", f"break dwarf_debug.doir:{bp_entry_line}",
					"-ex", f"break dwarf_debug.doir:{bp_ret_line}",
					"-ex", "run",
					"-ex", "bt",
					"-ex", "print a",
					"-ex", "print b",
					"-ex", "print pt->x",
					"-ex", "print pt->y",
					"-ex", "continue",
					"-ex", "print final_val",
					"-ex", "continue",
					str(binary),
				]
				dbg = subprocess.run(gdb_cmd, capture_output=True, text=True, timeout=30)
				if dbg.returncode != 0:
					return [f"dwarf_debug.doir: `gdb -batch` failed (exit {dbg.returncode}): {dbg.stderr.strip()}\n{dbg.stdout}"]
				for expected in (
					"compute_sum",
					f"dwarf_debug.doir:{bp_entry_line}",
					"$1 = 10",
					"$2 = 20",
					"$3 = 3",
					"$4 = 4",
					"$5 = 37",
				):
					if expected not in dbg.stdout:
						return [f"dwarf_debug.doir: `gdb -batch` output missing `{expected}`:\n{dbg.stdout}"]
		return []


def check_builtin_registry_and_overlay():
	"""Verifies zero-header default `x86_linux` builds via `builtin.doir`, `$DOIR_BUILTIN` / `$XDG_CONFIG_HOME` overlays, and builtin-target build scripts."""
	source = NATIVE_DIR / "default_host.doir"
	base_env = {key: value for key, value in os.environ.items() if key not in ("DOIR_BUILTIN", "XDG_CONFIG_HOME")}
	base_env["DOIR_BUILTIN"] = "none"
	with tempfile.TemporaryDirectory() as directory:
		# 1. Default host (`x86_linux`) builds and runs directly with no `// backends:` header.
		built = subprocess.run([str(DOIR), str(source)], cwd=directory, env=base_env, capture_output=True, text=True, timeout=60)
		if built.returncode != 0:
			return [f"builtin.doir default host build failed (exit {built.returncode}): {built.stderr.strip()}"]
		binary = pathlib.Path(directory) / "program"
		if not binary.exists():
			return ["builtin.doir default host build did not emit `program`"]
		problems = check_readelf(binary, expect_dynamic=True, required_symbols=("write", "exit"))
		if problems:
			return problems
		if can_execute_linux_x64():
			os.chmod(binary, 0o755)
			ran = subprocess.run([str(binary)], capture_output=True, text=True, timeout=30)
			if ran.returncode != 0 or ran.stdout != "default host ok\n":
				return [f"builtin.doir default host binary returned {ran.returncode}, stdout={ran.stdout!r}"]
	with tempfile.TemporaryDirectory() as directory:
		# 2. Optional user overlay via `$XDG_CONFIG_HOME/doir/builtin.doir` overrides default host to `targets.c11`.
		xdg_dir = pathlib.Path(directory) / "xdg"
		overlay_file = xdg_dir / "doir" / "builtin.doir"
		overlay_file.parent.mkdir(parents=True, exist_ok=True)
		overlay_file.write_text("_ : compiler.level = compiler.levels.set_host(targets.c11)\n", encoding="utf-8")
		xdg_env = {key: value for key, value in os.environ.items() if key != "DOIR_BUILTIN"}
		xdg_env["XDG_CONFIG_HOME"] = str(xdg_dir)
		built = subprocess.run([str(DOIR), str(source)], cwd=directory, env=xdg_env, capture_output=True, text=True, timeout=60)
		if built.returncode != 0:
			return [f"XDG builtin.doir overlay build failed (exit {built.returncode}): {built.stderr.strip()}"]
		c_out = pathlib.Path(directory) / "program.c"
		if not c_out.exists() or "Generated by DOIR C11 backend" not in c_out.read_text(encoding="utf-8"):
			return ["XDG builtin.doir overlay (`set_host(targets.c11)`) did not emit C11 `program.c`"]
		# 3. `$DOIR_BUILTIN` overrides `$XDG_CONFIG_HOME` and can register a custom target used by a build script.
		custom_overlay = pathlib.Path(directory) / "custom_builtin.doir"
		arch_rel = os.path.relpath(ROOT / "architectures/architecture.c.doir", directory)
		abi_rel = os.path.relpath(ROOT / "abis/abi.c.doir", directory)
		os_rel = os.path.relpath(ROOT / "os/os.c.doir", directory)
		fmt_rel = os.path.relpath(ROOT / "formats/format.c.doir", directory)
		custom_overlay.write_text(
			"my_c_backend : namespace = {\n"
			f'\tarch_path : compiler.byte_pointer = "{arch_rel}"\n'
			"\t_ : compiler.pointer_sized = compiler.paste_file(arch_path)\n"
			f'\tabi_path : compiler.byte_pointer = "{abi_rel}"\n'
			"\t_ : compiler.pointer_sized = compiler.paste_file(abi_path)\n"
			f'\tos_path : compiler.byte_pointer = "{os_rel}"\n'
			"\t_ : compiler.pointer_sized = compiler.paste_file(os_path)\n"
			'\toutput_path : compiler.byte_pointer = "my_custom.c"\n'
			'\theader_path : compiler.byte_pointer = ""\n'
			f'\tformat_path : compiler.byte_pointer = "{fmt_rel}"\n'
			"\t_ : compiler.pointer_sized = compiler.paste_file(format_path)\n"
			"}\n"
			"export targets : namespace = {\n"
			"\texport my_c : compiler.level = compiler.levels.make(my_c_backend)\n"
			"\t_ : compiler.level = compiler.levels.lower_to(my_c, compiler.levels.builtin, my_c_backend.machine.schedule)\n"
			"\t_ : compiler.level = compiler.levels.lower_to(std.level, my_c, my_c_backend.machine.std_schedule)\n"
			"}\n",
			encoding="utf-8",
		)
		script = pathlib.Path(directory) / "build.doir"
		src_rel = os.path.relpath(source, directory)
		script.write_text(
			f'src : compiler.byte_pointer = "{src_rel}"\n'
			'out_elf : compiler.byte_pointer = "script_elf"\n'
			'out_c : compiler.byte_pointer = "script_custom.c"\n'
			"_ : compiler.pointer_sized = compiler.build.executable(src, targets.x86_linux, out_elf)\n"
			"_ : compiler.pointer_sized = compiler.build.executable(src, targets.my_c, out_c)\n",
			encoding="utf-8",
		)
		ov_env = dict(xdg_env)
		ov_env["DOIR_BUILTIN"] = str(custom_overlay)
		built_script = subprocess.run([str(DOIR), str(script)], cwd=directory, env=ov_env, capture_output=True, text=True, timeout=120)
		if built_script.returncode != 0:
			return [f"DOIR_BUILTIN custom target build script failed (exit {built_script.returncode}): {built_script.stderr.strip()}"]
		if not (pathlib.Path(directory) / "script_elf").exists() or not (pathlib.Path(directory) / "script_custom.c").exists():
			return ["DOIR_BUILTIN build script did not emit both `script_elf` and `script_custom.c`"]
	return []


def check_extern_globals():
	"""Verifies valueless `I-Extern` globals/TLS/functions, exported statics, `.o`/`.so` mixed-C linking, and negative diagnostics."""
	with tempfile.TemporaryDirectory() as directory:
		out_dir = pathlib.Path(directory)
		script = NATIVE_DIR / f".extern_build_{os.getpid()}.doir"
		try:
			script.write_text(
				"// backends: backends.linux_elf.doir\n"
				'src : compiler.byte_pointer = "extern_globals_lib.doir"\n'
				'o_out : compiler.byte_pointer = "extern_globals_lib.o"\n'
				'so_out : compiler.byte_pointer = "libextern_globals.so"\n'
				"_ : compiler.pointer_sized = compiler.build.object_file(src, targets.linux, o_out)\n"
				"_ : compiler.pointer_sized = compiler.build.native_library(src, targets.linux, so_out)\n",
				encoding="utf-8",
			)
			built = build_program(script, directory)
		finally:
			if script.exists():
				script.unlink()
		if built.returncode != 0:
			return [f"extern_globals: .o/.so build failed (exit {built.returncode}): {built.stderr.strip()}"]
		obj_path = out_dir / "extern_globals_lib.o"
		so_path = out_dir / "libextern_globals.so"
		if not obj_path.exists() or not so_path.exists():
			return ["extern_globals: missing `.o` or `.so` artifact"]
		readelf = shutil.which("readelf")
		if readelf is not None:
			re_o = subprocess.run([readelf, "-s", "-r", str(obj_path)], capture_output=True, text=True, timeout=30)
			if re_o.returncode != 0 or re_o.stderr.strip():
				return [f"extern_globals.o: readelf failed: {re_o.stderr.strip()}"]
			for token in ("R_X86_64_REX_GOTP", "R_X86_64_GOTTPOFF", "R_X86_64_PLT32", "doir_global", "doir_tls", "doir_weak", "c_global", "c_tls"):
				if token not in re_o.stdout:
					return [f"extern_globals.o: readelf missing `{token}`"]
			re_so = subprocess.run([readelf, "-Ws", "-r", "-l", str(so_path)], capture_output=True, text=True, timeout=30)
			if re_so.returncode != 0 or re_so.stderr.strip():
				return [f"libextern_globals.so: readelf failed: {re_so.stderr.strip()}"]
		cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
		if can_execute_linux_x64() and cc is not None:
			host_c = NATIVE_DIR / "extern_globals_host.c"
			bin_o = out_dir / "test_o"
			comp_o = subprocess.run([cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", str(host_c), str(obj_path), "-o", str(bin_o), "-lpthread"], capture_output=True, text=True, timeout=30)
			if comp_o.returncode != 0:
				return [f"extern_globals .o link failed:\n{comp_o.stderr.strip()}"]
			run_o = subprocess.run([str(bin_o)], capture_output=True, text=True, timeout=30)
			if run_o.returncode != 0 or run_o.stdout != "extern_globals ok\n":
				return [f"extern_globals .o run failed (exit {run_o.returncode}): {run_o.stdout!r}"]
			bin_so = out_dir / "test_so"
			comp_so = subprocess.run([cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-Wl,--export-dynamic", str(host_c), str(so_path), f"-Wl,-rpath,{directory}", "-o", str(bin_so), "-lpthread"], capture_output=True, text=True, timeout=30)
			if comp_so.returncode != 0:
				return [f"extern_globals .so link failed:\n{comp_so.stderr.strip()}"]
			run_so = subprocess.run([str(bin_so)], capture_output=True, text=True, timeout=30)
			if run_so.returncode != 0 or run_so.stdout != "extern_globals ok\n":
				return [f"extern_globals .so run failed (exit {run_so.returncode}): {run_so.stdout!r}"]
		negatives = (
			("valueless_non_ptr", "// backends: backends.linux_elf.doir\nbad : std.i32\n", "I-Extern:"),
			("valueless_in_fn", "// backends: backends.linux_elf.doir\ni32_ptr : type = std.types.pointer(std.i32)\nf : () -> void = {\n\tlocal_bad : i32_ptr\n\t_ : _ = std.return(std.nothing)\n}\n_ : void = f()\n", "I-Extern:"),
			("comptime_extern", "// backends: backends.linux_elf.doir\ni32_ptr : type = std.types.pointer(std.i32)\nc_ext : i32_ptr\nread_t : type = (p: i32_ptr) -> std.i32\n_ : type = std.types.always_comptime(read_t)\nread : read_t = {\n\tv : std.i32 = std.pointers.load(p)\n\t_ : _ = std.return(v)\n}\nval : std.i32 = read(c_ext)\n", "I-Extern:"),
			("unbound_exec", "// backends: backends.linux_elf.doir\ni32_ptr : type = std.types.pointer(std.i32)\nc_ext : i32_ptr\np : i32_ptr = std.comptime_to_runtime(c_ext)\n_ : std.i32 = std.pointers.load(p)\n", "I-Extern:"),
		)
		for tag, src_text, rule in negatives:
			neg_path = NATIVE_DIR / f".neg_{tag}_{os.getpid()}.doir"
			try:
				neg_path.write_text(src_text, encoding="utf-8")
				ran = build_program(neg_path, directory)
			finally:
				if neg_path.exists():
					neg_path.unlink()
			out_text = ran.stdout + ran.stderr
			if ran.returncode == 0 or rule not in out_text:
				return [f"extern_globals negative `{tag}` expected `{rule}` failure, got rc={ran.returncode}:\n{out_text.strip()}"]
	return []


def check_static_relocs_pie_and_static():
	"""Verifies PIE static relocations (`GNU_RELRO`, `.data.rel.ro`, `H-Det`) and static non-PIE `ET_EXEC` patched data relocations."""
	readelf = shutil.which("readelf")
	with tempfile.TemporaryDirectory() as directory:
		jit_dir = pathlib.Path(directory) / "jit"
		mizu_dir = pathlib.Path(directory) / "mizu"
		static_dir = pathlib.Path(directory) / "static"
		jit_dir.mkdir()
		mizu_dir.mkdir()
		static_dir.mkdir()
		pie_src = NATIVE_DIR / "static_relocs.doir"
		built_jit = subprocess.run([str(DOIR), "--comptime-host=jit", str(pie_src)], cwd=jit_dir, capture_output=True, text=True, timeout=120)
		if built_jit.returncode != 0:
			return [f"static_relocs PIE (jit): build failed (exit {built_jit.returncode}): {built_jit.stderr.strip()}"]
		built_mizu = subprocess.run([str(DOIR), "--comptime-host=mizu", str(pie_src)], cwd=mizu_dir, capture_output=True, text=True, timeout=120)
		if built_mizu.returncode != 0:
			return [f"static_relocs PIE (mizu): build failed (exit {built_mizu.returncode}): {built_mizu.stderr.strip()}"]
		pie_jit = jit_dir / "program"
		pie_mizu = mizu_dir / "program"
		if not pie_jit.exists() or not pie_mizu.exists():
			return ["static_relocs PIE: missing `program` artifact"]
		if pie_jit.read_bytes() != pie_mizu.read_bytes():
			return ["static_relocs PIE: `H-Det` mismatch between `--comptime-host=jit` and `--comptime-host=mizu`"]
		problems = check_readelf(pie_jit, expect_dynamic=True, required_symbols=("stdout", "fflush", "exit"))
		if problems:
			return problems
		if readelf is not None:
			re_pie = subprocess.run([readelf, "-lW", "-rW", str(pie_jit)], capture_output=True, text=True, timeout=30)
			for token in ("GNU_RELRO", ".data.rel.ro", "R_X86_64_RELATIVE", "R_X86_64_64"):
				if token not in re_pie.stdout:
					return [f"static_relocs PIE: readelf missing `{token}`"]
		if can_execute_linux_x64():
			os.chmod(pie_jit, 0o755)
			ran = subprocess.run([str(pie_jit)], capture_output=True, text=True, timeout=30)
			if ran.returncode != 0:
				return [f"static_relocs PIE: exited {ran.returncode}, expected 0"]
		static_src = NATIVE_DIR / "static_relocs_static_elf.doir"
		built_static = build_program(static_src, static_dir)
		if built_static.returncode != 0:
			return [f"static_relocs_static_elf: build failed (exit {built_static.returncode}): {built_static.stderr.strip()}"]
		static_bin = static_dir / "program.elf"
		if not static_bin.exists():
			return ["static_relocs_static_elf: missing `program.elf` artifact"]
		problems = check_readelf(static_bin, expect_dynamic=False)
		if problems:
			return problems
		if readelf is not None:
			re_st = subprocess.run([readelf, "-hW", "-SW", "-x", ".data.rel.ro", str(static_bin)], capture_output=True, text=True, timeout=30)
			for token in ("EXEC (Executable file)", ".data.rel.ro", "00205000", "00105000"):
				if token not in re_st.stdout:
					return [f"static_relocs_static_elf: readelf missing `{token}`:\n{re_st.stdout}"]
	return []


def check_static_relocs_lib_and_negatives():
	"""Verifies mixed-C `.o`/`.so` static data relocations and negative `MEM-Escape`, `MEM-TLS`, and frozen `MEM-Access` diagnostics."""
	with tempfile.TemporaryDirectory() as directory:
		out_dir = pathlib.Path(directory)
		script = NATIVE_DIR / f".static_relocs_build_{os.getpid()}.doir"
		try:
			script.write_text(
				"// backends: backends.linux_elf.doir\n"
				'src : compiler.byte_pointer = "static_relocs_lib.doir"\n'
				'o_out : compiler.byte_pointer = "static_relocs_lib.o"\n'
				'so_out : compiler.byte_pointer = "libstatic_relocs.so"\n'
				"_ : compiler.pointer_sized = compiler.build.object_file(src, targets.linux, o_out)\n"
				"_ : compiler.pointer_sized = compiler.build.native_library(src, targets.linux, so_out)\n",
				encoding="utf-8",
			)
			built = build_program(script, directory)
		finally:
			if script.exists():
				script.unlink()
		if built.returncode != 0:
			return [f"static_relocs_lib: .o/.so build failed (exit {built.returncode}): {built.stderr.strip()}"]
		obj_path = out_dir / "static_relocs_lib.o"
		so_path = out_dir / "libstatic_relocs.so"
		if not obj_path.exists() or not so_path.exists():
			return ["static_relocs_lib: missing `.o` or `.so` artifact"]
		readelf = shutil.which("readelf")
		if readelf is not None:
			re_o = subprocess.run([readelf, "-sW", "-rW", str(obj_path)], capture_output=True, text=True, timeout=30)
			if re_o.returncode != 0 or re_o.stderr.strip():
				return [f"static_relocs_lib.o: readelf failed: {re_o.stderr.strip()}"]
			for token in (".rela.data.rel.ro", ".rela.data", "R_X86_64_64", "doir_ops", "doir_node", "doir_ext_ref", "doir_desc", "c_host_arr"):
				if token not in re_o.stdout:
					return [f"static_relocs_lib.o: readelf missing `{token}`"]
			re_so = subprocess.run([readelf, "-lW", "-rW", str(so_path)], capture_output=True, text=True, timeout=30)
			if re_so.returncode != 0 or re_so.stderr.strip():
				return [f"libstatic_relocs.so: readelf failed: {re_so.stderr.strip()}"]
			for token in ("GNU_RELRO", ".data.rel.ro", "R_X86_64_RELATIVE", "R_X86_64_64"):
				if token not in re_so.stdout:
					return [f"libstatic_relocs.so: readelf missing `{token}`"]
		cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
		if can_execute_linux_x64() and cc is not None:
			host_c = NATIVE_DIR / "static_relocs_host.c"
			bin_o = out_dir / "relocs_o"
			comp_o = subprocess.run([cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", str(host_c), str(obj_path), "-o", str(bin_o)], capture_output=True, text=True, timeout=30)
			if comp_o.returncode != 0:
				return [f"static_relocs .o link failed:\n{comp_o.stderr.strip()}"]
			run_o = subprocess.run([str(bin_o)], capture_output=True, text=True, timeout=30)
			if run_o.returncode != 0:
				return [f"static_relocs .o run failed (exit {run_o.returncode}): {run_o.stderr.strip()}"]
			bin_so = out_dir / "relocs_so"
			comp_so = subprocess.run([cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-Wl,--export-dynamic", str(host_c), str(so_path), f"-Wl,-rpath,{directory}", "-o", str(bin_so)], capture_output=True, text=True, timeout=30)
			if comp_so.returncode != 0:
				return [f"static_relocs .so link failed:\n{comp_so.stderr.strip()}"]
			run_so = subprocess.run([str(bin_so)], capture_output=True, text=True, timeout=30)
			if run_so.returncode != 0:
				return [f"static_relocs .so run failed (exit {run_so.returncode}): {run_so.stderr.strip()}"]
		negatives = (
			("escape_stack", "// backends: backends.linux_elf.doir\ni32_ptr : type = std.types.pointer(std.i32)\ni32_ptr_ptr : type = std.types.pointer(i32_ptr)\nslot : i32_ptr_ptr = std.static.allocate(i32_ptr)\ninit_t : type = (s: i32_ptr_ptr) -> std.i32\n_ : type = std.types.always_comptime(init_t)\ninit : init_t = {\n\tlocal : i32_ptr = std.stack.allocate(std.i32)\n\t_ : i32_ptr = std.pointers.store(s, local)\n\tok : std.i32 = 1\n\t_ : _ = std.return(ok)\n}\n_ : std.i32 = init(slot)\n", "MEM-Escape:"),
			("escape_heap", "// backends: backends.linux_elf.doir\nbyte_ptr_ptr : type = std.types.pointer(std.byte_pointer)\nslot : byte_ptr_ptr = std.static.allocate(std.byte_pointer)\ninit_t : type = (s: byte_ptr_ptr) -> std.i32\n_ : type = std.types.always_comptime(init_t)\ninit : init_t = {\n\tsz : std.pointer_sized = 16\n\tal : std.pointer_sized = 8\n\thp : std.byte_pointer = std.os.heap.allocate(sz, al)\n\t_ : std.byte_pointer = std.pointers.store(s, hp)\n\tok : std.i32 = 1\n\t_ : _ = std.return(ok)\n}\n_ : std.i32 = init(slot)\n", "MEM-Escape:"),
			("escape_raw_str", "// backends: backends.linux_elf.doir\nbyte_ptr_ptr : type = std.types.pointer(std.byte_pointer)\nslot : byte_ptr_ptr = std.static.allocate(std.byte_pointer)\nraw : std.null_terminated_string = \"ephemeral\"\ninit_t : type = (s: byte_ptr_ptr, p: std.byte_pointer) -> std.i32\n_ : type = std.types.always_comptime(init_t)\ninit : init_t = {\n\t_ : std.byte_pointer = std.pointers.store(s, p)\n\tok : std.i32 = 1\n\t_ : _ = std.return(ok)\n}\n_ : std.i32 = init(slot, raw)\n", "MEM-Escape:"),
			("tls_in_static", "// backends: backends.linux_elf.doir\ni32_ptr : type = std.types.pointer(std.i32)\ni32_ptr_ptr : type = std.types.pointer(i32_ptr)\nslot : i32_ptr_ptr = std.static.allocate(i32_ptr)\ntls_v : i32_ptr = std.static.allocate_thread_local(std.i32)\ninit_t : type = (s: i32_ptr_ptr, t: i32_ptr) -> std.i32\n_ : type = std.types.always_comptime(init_t)\ninit : init_t = {\n\t_ : i32_ptr = std.pointers.store(s, t)\n\tok : std.i32 = 1\n\t_ : _ = std.return(ok)\n}\n_ : std.i32 = init(slot, tls_v)\n", "MEM-TLS:"),
			("write_frozen", "// backends: backends.linux_elf.doir\ni32_ptr : type = std.types.pointer(std.i32)\nslot : i32_ptr = std.static.allocate(std.i32)\ninit_t : type = (s: i32_ptr) -> std.i32\n_ : type = std.types.always_comptime(init_t)\ninit : init_t = {\n\tfr : i32_ptr = std.static.freeze_read_only(s)\n\tv : std.i32 = 9\n\t_ : std.i32 = std.pointers.store(fr, v)\n\tok : std.i32 = 1\n\t_ : _ = std.return(ok)\n}\n_ : std.i32 = init(slot)\n", "MEM-Access:"),
			("freeze_tls", "// backends: backends.linux_elf.doir\ni32_ptr : type = std.types.pointer(std.i32)\ntls_v : i32_ptr = std.static.allocate_thread_local(std.i32)\n_ : i32_ptr = std.static.freeze_read_only(tls_v)\n", "MEM-TLS:"),
		)
		for tag, src_text, rule in negatives:
			neg_path = NATIVE_DIR / f".neg_reloc_{tag}_{os.getpid()}.doir"
			try:
				neg_path.write_text(src_text, encoding="utf-8")
				ran = build_program(neg_path, directory)
			finally:
				if neg_path.exists():
					neg_path.unlink()
			out_text = ran.stdout + ran.stderr
			if ran.returncode == 0 or rule not in out_text:
				return [f"static_relocs negative `{tag}` expected `{rule}` failure, got rc={ran.returncode}:\n{out_text.strip()}"]
	return []


def check_variadic_lib_and_negatives():
	"""Verifies mixed-C `runtime_variadic` `.o`/`.so` interop with `variadic_host.c`, `std.variadic.available() == 0` on x86-32, and `T-Optional`/`F-Pack` diagnostics."""
	lib_src = (NATIVE_DIR / "variadic_lib.doir").resolve()
	with tempfile.TemporaryDirectory() as directory:
		out_dir = pathlib.Path(directory)
		script = NATIVE_DIR / f".build_variadic_lib_{os.getpid()}.doir"
		try:
			script.write_text(
				"// backends: backends.linux_elf.doir\n"
				f'src : compiler.byte_pointer = "{lib_src.as_posix()}"\n'
				'out_o : compiler.byte_pointer = "variadic_lib.o"\n'
				'out_so : compiler.byte_pointer = "libvariadic_lib.so"\n'
				"_ : compiler.pointer_sized = compiler.build.object_file(src, targets.linux, out_o)\n"
				"_ : compiler.pointer_sized = compiler.build.native_library(src, targets.linux, out_so)\n",
				encoding="utf-8",
			)
			built = build_program(script, directory)
		finally:
			if script.exists():
				script.unlink()
		if built.returncode != 0:
			return [f"variadic_lib: .o/.so build failed (exit {built.returncode}): {built.stderr.strip()}"]
		obj_path = out_dir / "variadic_lib.o"
		so_path = out_dir / "libvariadic_lib.so"
		if not obj_path.exists() or not so_path.exists():
			return ["variadic_lib: missing `.o` or `.so` artifact"]
		cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
		if can_execute_linux_x64() and cc is not None:
			host_c = NATIVE_DIR / "variadic_host.c"
			bin_o = out_dir / "variadic_o"
			comp_o = subprocess.run([cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", str(host_c), str(obj_path), "-o", str(bin_o)], capture_output=True, text=True, timeout=30)
			if comp_o.returncode != 0:
				return [f"variadic_lib .o link failed:\n{comp_o.stderr.strip()}"]
			run_o = subprocess.run([str(bin_o)], capture_output=True, text=True, timeout=30)
			if run_o.returncode != 0 or run_o.stdout != "variadic_host ok\n":
				return [f"variadic_lib .o run failed (exit {run_o.returncode}, stdout={run_o.stdout!r}): {run_o.stderr.strip()}"]
			bin_so = out_dir / "variadic_so"
			comp_so = subprocess.run([cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-Wl,--export-dynamic", str(host_c), str(so_path), f"-Wl,-rpath,{directory}", "-o", str(bin_so)], capture_output=True, text=True, timeout=30)
			if comp_so.returncode != 0:
				return [f"variadic_lib .so link failed:\n{comp_so.stderr.strip()}"]
			run_so = subprocess.run([str(bin_so)], capture_output=True, text=True, timeout=30)
			if run_so.returncode != 0 or run_so.stdout != "variadic_host ok\n":
				return [f"variadic_lib .so run failed (exit {run_so.returncode}, stdout={run_so.stdout!r}): {run_so.stderr.strip()}"]
		# Positive T-Optional probe: x86-32 backend without `machine.va_list` reports `std.variadic.available() == 0` and builds cleanly.
		opt_probe = NATIVE_DIR / f".pos_variadic_avail32_{os.getpid()}.doir"
		try:
			opt_probe.write_text(
				"// backends: backends.linux_elf32.doir\n"
				"avail : std.u1 = std.variadic.available()\n"
				"absent : std.u1 = std.logical_not(avail)\n"
				'msg : std.null_terminated_string = "x86-32 must report variadic unavailable"\n'
				"_ : void = std.diagnostics.assert(absent, msg)\n"
				"z : std.u8 = 0\n"
				"z_rt : std.u8 = std.comptime_to_runtime(z)\n"
				"_ : void = std.os.process.exit(z_rt)\n",
				encoding="utf-8",
			)
			opt_ran = build_program(opt_probe, directory)
		finally:
			if opt_probe.exists():
				opt_probe.unlink()
		if opt_ran.returncode != 0:
			return [f"variadic T-Optional probe on linux32 failed (exit {opt_ran.returncode}):\n{opt_ran.stderr.strip()}"]
		# Negative diagnostics: missing `machine.va_list`, `va_start` outside `runtime_variadic`, non-pack `runtime_variadic`.
		negatives = (
			("missing_va_list", "// backends: backends.linux_elf32.doir\nva_ptr : type = std.types.pointer(std.u8)\nf_t : type = (n: std.i32, rest: pack) -> std.i32\n_ : type = std.functions.runtime_variadic(f_t)\nf : f_t = {\n\tp : va_ptr = std.stack.allocate(std.u8)\n\t_ : void = std.variadic.start(p)\n\t_ : _ = std.return(n)\n}\nc0 : std.i32 = 0\nr0 : std.i32 = std.comptime_to_runtime(c0)\n_ : std.i32 = f(r0)\nz : std.u8 = 0\nz_rt : std.u8 = std.comptime_to_runtime(z)\n_ : void = std.os.process.exit(z_rt)\n", "T-Optional:"),
			("start_outside", "// backends: backends.linux_elf.doir\nva_ptr : type = std.types.pointer(std.variadic.list)\nf_t : type = (n: std.i32) -> std.i32\n_ : type = std.types.never_comptime(f_t)\nf : f_t = {\n\tap : va_ptr = std.stack.allocate(std.variadic.list)\n\t_ : void = std.variadic.start(ap)\n\t_ : _ = std.return(n)\n}\nc0 : std.i32 = 0\nr0 : std.i32 = std.comptime_to_runtime(c0)\n_ : std.i32 = f(r0)\nz : std.u8 = 0\nz_rt : std.u8 = std.comptime_to_runtime(z)\n_ : void = std.os.process.exit(z_rt)\n", "F-Pack:"),
			("non_pack_mod", "// backends: backends.linux_elf.doir\nf_t : type = (n: std.i32) -> std.i32\n_ : type = std.functions.runtime_variadic(f_t)\n", "F-Pack:"),
		)
		for tag, src_text, rule in negatives:
			neg_path = NATIVE_DIR / f".neg_variadic_{tag}_{os.getpid()}.doir"
			try:
				neg_path.write_text(src_text, encoding="utf-8")
				ran = build_program(neg_path, directory)
			finally:
				if neg_path.exists():
					neg_path.unlink()
			out_text = ran.stdout + ran.stderr
			if ran.returncode == 0 or rule not in out_text:
				return [f"variadic negative `{tag}` expected `{rule}` failure, got rc={ran.returncode}:\n{out_text.strip()}"]
	return []


def check_wide_abi_and_optional():
	"""Verifies mixed-C `u128`/`i128`/`f80`/`_Complex long double` `.o`/`.so` ABI interop with `wide_abi_host.c`, `T-Optional` absence on x86-32, and `std.types.complex` validation diagnostics."""
	lib_src = (NATIVE_DIR / "wide_abi_lib.doir").resolve()
	with tempfile.TemporaryDirectory() as directory:
		out_dir = pathlib.Path(directory)
		script = NATIVE_DIR / f".build_wide_abi_lib_{os.getpid()}.doir"
		try:
			script.write_text(
				"// backends: backends.linux_elf.doir\n"
				f'src : compiler.byte_pointer = "{lib_src.as_posix()}"\n'
				'out_o : compiler.byte_pointer = "wide_abi_lib.o"\n'
				'out_so : compiler.byte_pointer = "libwide_abi_lib.so"\n'
				"_ : compiler.pointer_sized = compiler.build.object_file(src, targets.linux, out_o)\n"
				"_ : compiler.pointer_sized = compiler.build.native_library(src, targets.linux, out_so)\n",
				encoding="utf-8",
			)
			built = build_program(script, directory)
		finally:
			if script.exists():
				script.unlink()
		if built.returncode != 0:
			return [f"wide_abi_lib: .o/.so build failed (exit {built.returncode}): {built.stderr.strip()}"]
		obj_path = out_dir / "wide_abi_lib.o"
		so_path = out_dir / "libwide_abi_lib.so"
		if not obj_path.exists() or not so_path.exists():
			return ["wide_abi_lib: missing `.o` or `.so` artifact"]
		cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
		if can_execute_linux_x64() and cc is not None:
			host_c = NATIVE_DIR / "wide_abi_host.c"
			bin_o = out_dir / "wide_abi_o"
			comp_o = subprocess.run([cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", str(host_c), str(obj_path), "-lm", "-o", str(bin_o)], capture_output=True, text=True, timeout=30)
			if comp_o.returncode != 0:
				return [f"wide_abi_lib .o link failed:\n{comp_o.stderr.strip()}"]
			run_o = subprocess.run([str(bin_o)], capture_output=True, text=True, timeout=30)
			if run_o.returncode != 0 or run_o.stdout != "wide_abi_host ok\n":
				return [f"wide_abi_lib .o run failed (exit {run_o.returncode}, stdout={run_o.stdout!r}): {run_o.stderr.strip()}"]
			bin_so = out_dir / "wide_abi_so"
			comp_so = subprocess.run([cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-Wl,--export-dynamic", str(host_c), str(so_path), f"-Wl,-rpath,{directory}", "-lm", "-o", str(bin_so)], capture_output=True, text=True, timeout=30)
			if comp_so.returncode != 0:
				return [f"wide_abi_lib .so link failed:\n{comp_so.stderr.strip()}"]
			run_so = subprocess.run([str(bin_so)], capture_output=True, text=True, timeout=30)
			if run_so.returncode != 0 or run_so.stdout != "wide_abi_host ok\n":
				return [f"wide_abi_lib .so run failed (exit {run_so.returncode}, stdout={run_so.stdout!r}): {run_so.stderr.strip()}"]
		# Positive T-Optional probe: x86-32 backend omits `u128`/`i128`/`f80` and compiles cleanly.
		opt_probe = NATIVE_DIR / f".pos_wide_opt32_{os.getpid()}.doir"
		try:
			opt_probe.write_text(
				"// backends: backends.linux_elf32.doir\n"
				"%128 : std.pointer_sized = 128\n"
				"%80 : std.pointer_sized = 80\n"
				"c0 : std.u1 = 0\n"
				"c1 : std.u1 = 1\n"
				"has_u : std.u1 = std.numbers.integer_available(%128, c0)\n"
				"has_i : std.u1 = std.numbers.integer_available(%128, c1)\n"
				"has_f : std.u1 = std.numbers.float_available(%80)\n"
				"no_u : std.u1 = std.logical_not(has_u)\n"
				"no_i : std.u1 = std.logical_not(has_i)\n"
				"no_f : std.u1 = std.logical_not(has_f)\n"
				'msg : std.null_terminated_string = "x86-32 must omit optional u128/i128/f80"\n'
				"_ : void = std.diagnostics.assert(no_u, msg)\n"
				"_ : void = std.diagnostics.assert(no_i, msg)\n"
				"_ : void = std.diagnostics.assert(no_f, msg)\n"
				"z : std.u8 = 0\n"
				"z_rt : std.u8 = std.comptime_to_runtime(z)\n"
				"_ : void = std.os.process.exit(z_rt)\n",
				encoding="utf-8",
			)
			opt_ran = build_program(opt_probe, directory)
		finally:
			if opt_probe.exists():
				opt_probe.unlink()
		if opt_ran.returncode != 0:
			return [f"wide T-Optional probe on linux32 failed (exit {opt_ran.returncode}):\n{opt_ran.stderr.strip()}"]
		# Negative diagnostics for `std.types.complex` validation (`M-Flag`).
		negatives = (
			("complex_int", "// backends: backends.linux_elf.doir\nBad : type = { a : std.i64 ; b : std.i64 ; }\n_ : type = std.types.complex(Bad)\n", "M-Flag:"),
			("complex_union", "// backends: backends.linux_elf.doir\nBad : type = { a : std.f64 ; b : std.f64 ; }\n_ : type = std.types.union(Bad)\n_ : type = std.types.complex(Bad)\n", "M-Flag:"),
			("complex_three", "// backends: backends.linux_elf.doir\nBad : type = { a : std.f64 ; b : std.f64 ; c : std.f64 ; }\n_ : type = std.types.complex(Bad)\n", "M-Flag:"),
		)
		for tag, src_text, rule in negatives:
			neg_path = NATIVE_DIR / f".neg_wide_{tag}_{os.getpid()}.doir"
			try:
				neg_path.write_text(src_text, encoding="utf-8")
				ran = build_program(neg_path, directory)
			finally:
				if neg_path.exists():
					neg_path.unlink()
			out_text = ran.stdout + ran.stderr
			if ran.returncode == 0 or rule not in out_text:
				return [f"wide negative `{tag}` expected `{rule}` failure, got rc={ran.returncode}:\n{out_text.strip()}"]
	return []


def check_wave_b_seams():
	"""Verifies Phase 15.6 Wave B pluggable ECRS `assign_registers`, target relocation kinds >= 64 (`compiler_impl.apply_relocation`), and rejection of reserved relocation kinds 6..63."""
	problems = check_linux_elf("custom_relocation.doir", "custom reloc ok\n", 47, ("write", "exit"))
	if problems:
		return problems
	with tempfile.TemporaryDirectory() as directory:
		mizu_prog = ROOT / "tests" / "mizu" / "pluggable_regalloc.doir"
		dbg = subprocess.run([str(DOIR), "--debug-print", "--verify-passes", str(mizu_prog)], cwd=directory, capture_output=True, text=True, timeout=60)
		if dbg.returncode != 0:
			return [f"pluggable_regalloc.doir --debug-print failed (exit {dbg.returncode}): {dbg.stderr.strip()}"]
		if "reg=r30" not in dbg.stdout or "reg=r1\n" in dbg.stdout or "reg=r1 " in dbg.stdout:
			return [f"pluggable_regalloc.doir did not emit custom ECRS registers r30+:\n{dbg.stdout[:1200]}"]
		# Negative O-Fixup probe: reserved relocation kind 6 must be rejected.
		neg_backend = pathlib.Path(directory) / "backends.bad_reloc.doir"
		arch_rel = os.path.relpath(ROOT / "architectures/architecture.x86.doir", directory)
		abi_rel = os.path.relpath(ROOT / "abis/abi.x86_64.sysv.doir", directory)
		os_rel = os.path.relpath(ROOT / "os/os.freestanding.doir", directory)
		fmt_rel = os.path.relpath(ROOT / "formats/format.flat.doir", directory)
		neg_backend.write_text(
			"bad_reloc_target : namespace = {\n"
			f'\tarch_path : compiler.byte_pointer = "{arch_rel}"\n'
			"\t_ : compiler.pointer_sized = compiler.paste_file(arch_path)\n"
			f'\tabi_path : compiler.byte_pointer = "{abi_rel}"\n'
			"\t_ : compiler.pointer_sized = compiler.paste_file(abi_path)\n"
			f'\tos_path : compiler.byte_pointer = "{os_rel}"\n'
			"\t_ : compiler.pointer_sized = compiler.paste_file(os_path)\n"
			'\toutput_path : compiler.byte_pointer = "bad.bin"\n'
			f'\tformat_path : compiler.byte_pointer = "{fmt_rel}"\n'
			"\t_ : compiler.pointer_sized = compiler.paste_file(format_path)\n"
			"\texport bad_reloc : namespace = {\n"
			"\t\temit_bad_t : type = (target_fn: compiler.entity) -> void\n"
			"\t\t_ : type = compiler.never_comptime(emit_bad_t)\n"
			"\t\temit_bad : emit_bad_t = {\n"
			"\t\t\tzero : compiler.pointer_sized = 0\n"
			"\t\t\tbad_kind : compiler.pointer_sized = 6\n"
			"\t\t\tpos : compiler.pointer_sized = compiler.position(object.code)\n"
			"\t\t\t_ : compiler.pointer_sized = x64.emit_u32(zero)\n"
			"\t\t\t_ : compiler.pointer_sized = compiler.relocate(object.code, pos, target_fn, bad_kind, zero)\n"
			"\t\t}\n"
			"\t}\n"
			"}\n"
			"export targets : namespace = {\n"
			"\texport bad : compiler.level = compiler.levels.make(bad_reloc_target)\n"
			"\t_ : compiler.level = compiler.levels.lower_to(bad, compiler.levels.builtin, bad_reloc_target.machine.schedule)\n"
			"\t_ : compiler.level = compiler.levels.lower_to(std.level, bad, bad_reloc_target.machine.std_schedule)\n"
			"\t_ : compiler.level = compiler.levels.set_host(bad)\n"
			"}\n",
			encoding="utf-8",
		)
		neg_prog = pathlib.Path(directory) / "bad_reloc.doir"
		neg_prog.write_text(
			"// backends: backends.bad_reloc.doir\n"
			"callee : () -> void = { _ : _ = std.return(std.nothing) ; }\n"
			"fn_ent : compiler.entity = std.meta.entity_of(callee)\n"
			"_ : void = callee()\n"
			"_ : void = bad_reloc.emit_bad(fn_ent)\n",
			encoding="utf-8",
		)
		ran_neg = subprocess.run([str(DOIR), str(neg_prog)], cwd=directory, capture_output=True, text=True, timeout=60)
		neg_out = ran_neg.stdout + ran_neg.stderr
		if ran_neg.returncode == 0 or "O-Reloc:" not in neg_out:
			return [f"reserved relocation kind 6 expected `O-Reloc:` failure, got rc={ran_neg.returncode}:\n{neg_out.strip()}"]
	return []


def check_defer_unwind():
	"""Verifies first-class exception-safe `std.defer` (`.eh_frame`, `.gcc_except_table`, `mark_no_unwind` elision, `H-Det`, C++ PIE + `-shared` `.so` unwinding, and pure C link without `libstdc++`)."""
	lib_src = (NATIVE_DIR / "defer_unwind_lib.doir").resolve()
	with tempfile.TemporaryDirectory() as directory:
		out_dir = pathlib.Path(directory)
		jit_dir = out_dir / "jit"
		mizu_dir = out_dir / "mizu"
		jit_dir.mkdir()
		mizu_dir.mkdir()
		script = NATIVE_DIR / f".build_defer_unwind_{os.getpid()}.doir"
		try:
			script.write_text(
				"// backends: backends.linux_elf.doir\n"
				f'src : compiler.byte_pointer = "{lib_src.as_posix()}"\n'
				'out_o : compiler.byte_pointer = "defer_unwind_lib.o"\n'
				"_ : compiler.pointer_sized = compiler.build.object_file(src, targets.linux, out_o)\n",
				encoding="utf-8",
			)
			built_jit = subprocess.run([str(DOIR), "--comptime-host=jit", str(script)], cwd=jit_dir, capture_output=True, text=True, timeout=120)
			built_mizu = subprocess.run([str(DOIR), "--comptime-host=mizu", str(script)], cwd=mizu_dir, capture_output=True, text=True, timeout=120)
		finally:
			if script.exists():
				script.unlink()
		if built_jit.returncode != 0:
			return [f"defer_unwind: jit .o build failed (exit {built_jit.returncode}): {built_jit.stderr.strip()}"]
		if built_mizu.returncode != 0:
			return [f"defer_unwind: mizu .o build failed (exit {built_mizu.returncode}): {built_mizu.stderr.strip()}"]
		obj_path = jit_dir / "defer_unwind_lib.o"
		mizu_obj = mizu_dir / "defer_unwind_lib.o"
		if not obj_path.exists() or not mizu_obj.exists():
			return ["defer_unwind: missing `.o` artifact"]
		if obj_path.read_bytes() != mizu_obj.read_bytes():
			return ["defer_unwind: `H-Det` mismatch between `--comptime-host=jit` and `--comptime-host=mizu`"]

		readelf = shutil.which("readelf")
		if readelf is not None:
			re_wf = subprocess.run([readelf, "-wf", str(obj_path)], capture_output=True, text=True, timeout=30)
			if re_wf.returncode != 0:
				return [f"defer_unwind.o: readelf -wf failed: {re_wf.stderr.strip()}"]
			for token in ('"zR"', '"zPLR"', "DW_CFA_offset: r6 (rbp)"):
				if token not in re_wf.stdout:
					return [f"defer_unwind.o: readelf -wf missing `{token}`:\n{re_wf.stdout}"]
			re_r = subprocess.run([readelf, "-SW", "-rW", str(obj_path)], capture_output=True, text=True, timeout=30)
			if re_r.returncode != 0 or re_r.stderr.strip():
				return [f"defer_unwind.o: readelf -SW -rW failed: {re_r.stderr.strip()}"]
			for token in (".gcc_except_table", ".rela.eh_frame", "R_X86_64_GOTPCREL", "__gcc_personality_v0", "_Unwind_Resume"):
				if token not in re_r.stdout:
					return [f"defer_unwind.o: readelf missing `{token}`"]
			# Verify `doir_noexcept_only` emits ZERO `_Unwind_Resume` calls.
			noex_hdr = "Relocation section '.rela.text.doir_noexcept_only'"
			if noex_hdr in re_r.stdout:
				noex_chunk = re_r.stdout.split(noex_hdr, 1)[1].split("Relocation section ", 1)[0]
				if "_Unwind_Resume" in noex_chunk:
					return [f"defer_unwind.o: doir_noexcept_only unexpectedly calls _Unwind_Resume:\n{noex_chunk}"]

		cxx = shutil.which("g++") or shutil.which("clang++")
		if can_execute_linux_x64() and cxx is not None:
			host_cpp = NATIVE_DIR / "defer_unwind_host.cpp"
			bin_pie = out_dir / "defer_unwind_pie"
			comp_pie = subprocess.run([cxx, "-std=c++20", "-O2", "-Wall", "-Wextra", "-Werror", str(host_cpp), str(obj_path), "-o", str(bin_pie)], capture_output=True, text=True, timeout=30)
			if comp_pie.returncode != 0:
				return [f"defer_unwind PIE link failed:\n{comp_pie.stderr.strip()}"]
			run_pie = subprocess.run([str(bin_pie)], capture_output=True, text=True, timeout=30)
			if run_pie.returncode != 0 or run_pie.stdout != "defer_unwind_host ok\n":
				return [f"defer_unwind PIE run failed (exit {run_pie.returncode}, stdout={run_pie.stdout!r}): {run_pie.stderr.strip()}"]

			# Build a PIC `-shared` `.so` from `defer_unwind_lib.o` to verify PIC-safe `.eh_frame` relocations.
			so_path = out_dir / "libdefer_unwind.so"
			comp_so_lib = subprocess.run([cxx, "-shared", str(obj_path), "-o", str(so_path)], capture_output=True, text=True, timeout=30)
			if comp_so_lib.returncode != 0:
				return [f"defer_unwind -shared link failed:\n{comp_so_lib.stderr.strip()}"]
			bin_so = out_dir / "defer_unwind_so"
			comp_so = subprocess.run([cxx, "-std=c++20", "-O2", "-Wall", "-Wextra", "-Werror", "-Wl,--export-dynamic", str(host_cpp), str(so_path), f"-Wl,-rpath,{out_dir}", "-o", str(bin_so)], capture_output=True, text=True, timeout=30)
			if comp_so.returncode != 0:
				return [f"defer_unwind .so host link failed:\n{comp_so.stderr.strip()}"]
			run_so = subprocess.run([str(bin_so)], capture_output=True, text=True, timeout=30)
			if run_so.returncode != 0 or run_so.stdout != "defer_unwind_host ok\n":
				return [f"defer_unwind .so run failed (exit {run_so.returncode}, stdout={run_so.stdout!r}): {run_so.stderr.strip()}"]

		# Pure C link check (no libstdc++ dependency): links with plain `cc` and runs normal paths.
		cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
		if can_execute_linux_x64() and cc is not None:
			c_driver = out_dir / "c_only.c"
			c_driver.write_text(
				"#include <stdio.h>\n"
				"static int sum = 0;\n"
				"void cpp_nothrow_log(int tag) { sum += tag; }\n"
				"void cpp_maybe_throw(int mode, int step) { (void)mode; sum += step; }\n"
				"int doir_run_defers(int mode, void (*cb)(int, int));\n"
				"int doir_noexcept_only(int x);\n"
				"int main(void) {\n"
				"\tint a = doir_run_defers(0, cpp_maybe_throw);\n"
				"\tint b = doir_noexcept_only(9);\n"
				"\tprintf(\"%d %d %d\\n\", a, b, sum);\n"
				"\treturn (a == 66 && b == 14) ? 0 : 1;\n"
				"}\n",
				encoding="utf-8",
			)
			bin_c = out_dir / "defer_unwind_c"
			comp_c = subprocess.run([cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", str(c_driver), str(obj_path), "-o", str(bin_c)], capture_output=True, text=True, timeout=30)
			if comp_c.returncode != 0:
				return [f"defer_unwind pure C link failed:\n{comp_c.stderr.strip()}"]
			run_c = subprocess.run([str(bin_c)], capture_output=True, text=True, timeout=30)
			if run_c.returncode != 0:
				return [f"defer_unwind pure C run failed (exit {run_c.returncode}): {run_c.stderr.strip()}"]
	return []


def check_debug_print():
	"""Verifies `doir --debug-print` prints ECRS-annotated source IR and lowered flat-ANF IR without writing artifacts."""
	with tempfile.TemporaryDirectory() as directory:
		ran_prog = subprocess.run([str(DOIR), "--debug-print", str(NATIVE_DIR / "calls.doir")], cwd=directory, capture_output=True, text=True, timeout=60)
		if ran_prog.returncode != 0:
			return [f"--debug-print calls.doir failed (exit {ran_prog.returncode}): {ran_prog.stderr.strip()}"]
		for token in ("// --- debug IR:", "type=#", "callee=#", "args=[", "// --- lowered flat-ANF IR", "reg="):
			if token not in ran_prog.stdout:
				return [f"--debug-print calls.doir missing `{token}`:\n{ran_prog.stdout[:1200]}"]
		if list(pathlib.Path(directory).iterdir()):
			return [f"--debug-print calls.doir unexpectedly wrote artifacts: {list(pathlib.Path(directory).iterdir())}"]
		ran_lib = subprocess.run([str(DOIR), "--debug-print", str(NATIVE_DIR / "build_lib.doir")], cwd=directory, capture_output=True, text=True, timeout=60)
		if ran_lib.returncode != 0 or "// --- debug IR:" not in ran_lib.stdout or "Export" not in ran_lib.stdout:
			return [f"--debug-print build_lib.doir failed (exit {ran_lib.returncode}): {ran_lib.stderr.strip()}"]
		ran_script = subprocess.run([str(DOIR), "--debug-print", str(NATIVE_DIR / "build_script.doir")], cwd=directory, capture_output=True, text=True, timeout=60)
		if ran_script.returncode != 0 or "// --- debug IR:" not in ran_script.stdout:
			return [f"--debug-print build_script.doir failed (exit {ran_script.returncode}): {ran_script.stderr.strip()}"]
		if list(pathlib.Path(directory).iterdir()):
			return [f"--debug-print build_script.doir unexpectedly wrote artifacts: {list(pathlib.Path(directory).iterdir())}"]
	return []


def check_custom_sections():
	"""Verifies `std.symbols.set_section` across ELF executables, relocatable `.o`, and flat binaries (`3.3d`)."""
	problems = check_linux_elf("custom_sections.doir", "custom_sections ok\n", 0, ("write", "exit"))
	if problems:
		return problems
	readelf = shutil.which("readelf")
	with tempfile.TemporaryDirectory() as directory:
		built = build_program(NATIVE_DIR / "custom_sections.doir", directory)
		if built.returncode != 0:
			return [f"custom_sections.doir: build failed: {built.stderr.strip()}"]
		binary = pathlib.Path(directory) / "program"
		if readelf is not None:
			sections = subprocess.run([readelf, "-SW", str(binary)], capture_output=True, text=True, timeout=30)
			for expected_sec in (".text.custom_hot", ".rodata.custom_tbl", ".data.custom_rw", ".text.custom_ns"):
				if expected_sec not in sections.stdout:
					return [f"custom_sections.doir ELF missing section `{expected_sec}`:\n{sections.stdout}"]
		# Also verify relocatable `.o` output preserves all custom sections.
		obj_script = pathlib.Path(directory) / "build_custom_obj.doir"
		obj_lib = pathlib.Path(directory) / "custom_lib.doir"
		obj_lib.write_text(
			"f_ex : compiler.pointer_sized = 1\n"
			"f_ro : compiler.pointer_sized = 0\n"
			"al16 : compiler.pointer_sized = 16\n"
			"n_hot : compiler.byte_pointer = \".text.obj_hot\"\n"
			"n_tbl : compiler.byte_pointer = \".rodata.obj_tbl\"\n"
			"s_hot : compiler.section = compiler.sections.make(n_hot, f_ex, al16)\n"
			"s_tbl : compiler.section = compiler.sections.make(n_tbl, f_ro, al16)\n"
			"v0 : std.u32 = 42\n"
			"u32_ptr : type = std.types.pointer(std.u32)\n"
			"export tbl : u32_ptr = std.static.allocate_read_only(v0)\n"
			"_ : _ = std.symbols.set_section(tbl, s_tbl)\n"
			"export read_tbl : () -> std.u32 = {\n"
			"\tp : u32_ptr = std.comptime_to_runtime(tbl)\n"
			"\tx : std.u32 = std.pointers.load(p)\n"
			"\t_ : _ = std.return(x)\n"
			"}\n"
			"_ : _ = std.symbols.set_section(read_tbl, s_hot)\n",
			encoding="utf-8",
		)
		rel_elf_be = os.path.relpath(NATIVE_DIR / "backends.linux_elf.doir", directory)
		rel_flat_be = os.path.relpath(NATIVE_DIR / "backends.freestanding_flat.doir", directory)
		obj_script.write_text(
			f"// backends: {rel_elf_be}\n"
			"src : compiler.byte_pointer = \"custom_lib.doir\"\n"
			"out : compiler.byte_pointer = \"custom_lib.o\"\n"
			"_ : compiler.pointer_sized = compiler.build.object_file(src, targets.linux, out)\n",
			encoding="utf-8",
		)
		built_obj = build_program(obj_script, directory)
		if built_obj.returncode != 0:
			return [f"custom_sections .o build failed: {built_obj.stderr.strip()}"]
		obj_path = pathlib.Path(directory) / "custom_lib.o"
		if not obj_path.exists():
			return ["custom_sections .o build did not produce `custom_lib.o`"]
		if readelf is not None:
			osec = subprocess.run([readelf, "-SW", str(obj_path)], capture_output=True, text=True, timeout=30)
			for expected_sec in (".text.obj_hot", ".rodata.obj_tbl"):
				if expected_sec not in osec.stdout:
					return [f"custom_sections `.o` missing section `{expected_sec}`:\n{osec.stdout}"]
		# Also verify flat format places custom fixed-address section bytes at exact offset.
		flat_prog = pathlib.Path(directory) / "custom_flat.doir"
		flat_prog.write_text(
			f"// backends: {rel_flat_be}\n"
			"f_ro : compiler.pointer_sized = 0\n"
			"al16 : compiler.pointer_sized = 16\n"
			"n_sig : compiler.byte_pointer = \"sig\"\n"
			"s_sig : compiler.section = compiler.sections.make(n_sig, f_ro, al16)\n"
			"sig_addr : compiler.pointer_sized = 0x100\n"
			"_ : compiler.section = compiler.sections.set_address(s_sig, sig_addr)\n"
			"magic : std.u32 = 0x12345678\n"
			"u32_ptr : type = std.types.pointer(std.u32)\n"
			"sig_slot : u32_ptr = std.static.allocate_read_only(magic)\n"
			"_ : _ = std.symbols.set_section(sig_slot, s_sig)\n"
			"sig_rt : u32_ptr = std.comptime_to_runtime(sig_slot)\n"
			"v : std.u32 = std.pointers.load(sig_rt)\n"
			"_ : _ = std.halt()\n",
			encoding="utf-8",
		)
		built_flat = build_program(flat_prog, directory)
		if built_flat.returncode != 0:
			return [f"custom_sections flat build failed: {built_flat.stderr.strip()}"]
		flat_bin = pathlib.Path(directory) / "program.bin"
		if not flat_bin.exists():
			return ["custom_sections flat build produced no `program.bin`"]
		raw = flat_bin.read_bytes()
		if len(raw) < 0x104 or raw[0x100:0x104] != b"\x78\x56\x34\x12":
			return [f"custom_sections flat binary missing magic at 0x100 (len={len(raw)}, slice={raw[0x100:0x104]!r})"]
	return []


def check_emit_ir_and_trace_comptime():
	"""Verifies `doir --emit-ir [symbol]` and `doir --trace-comptime` (`3.4`)."""
	with tempfile.TemporaryDirectory() as directory:
		# 1. `--emit-ir` full program output.
		ran_all = subprocess.run([str(DOIR), "--emit-ir", str(NATIVE_DIR / "calls.doir")], cwd=directory, capture_output=True, text=True, timeout=60)
		if ran_all.returncode != 0:
			return [f"--emit-ir calls.doir failed (exit {ran_all.returncode}): {ran_all.stderr.strip()}"]
		for token in ("// emitted IR: add_one", "add_one : (", "std.integer.add(", "// emitted IR: _start"):
			if token not in ran_all.stdout:
				return [f"--emit-ir calls.doir missing `{token}`:\n{ran_all.stdout[:1200]}"]
		if " // #" in ran_all.stdout:
			return ["--emit-ir output unexpectedly contains `#entity` debug annotations"]
		if list(pathlib.Path(directory).iterdir()):
			return [f"--emit-ir unexpectedly wrote artifacts: {list(pathlib.Path(directory).iterdir())}"]
		# 2. `--emit-ir [symbol]` positional filter and `--emit-ir=symbol`.
		for args in ([str(DOIR), "--emit-ir", "add_one", str(NATIVE_DIR / "calls.doir")], [str(DOIR), "--emit-ir=add_one", str(NATIVE_DIR / "calls.doir")]):
			ran_one = subprocess.run(args, cwd=directory, capture_output=True, text=True, timeout=60)
			if ran_one.returncode != 0:
				return [f"{' '.join(args)} failed (exit {ran_one.returncode}): {ran_one.stderr.strip()}"]
			if "// emitted IR: add_one" not in ran_one.stdout or "// emitted IR: _start" in ran_one.stdout:
				return [f"{' '.join(args)} did not filter cleanly:\n{ran_one.stdout}"]
		ran_missing = subprocess.run([str(DOIR), "--emit-ir=does_not_exist", str(NATIVE_DIR / "calls.doir")], cwd=directory, capture_output=True, text=True, timeout=60)
		if ran_missing.returncode == 0 or "no lowered symbol matching" not in ran_missing.stderr:
			return [f"--emit-ir=does_not_exist should have failed cleanly: rc={ran_missing.returncode} stderr={ran_missing.stderr!r}"]
		# 3. `--trace-comptime` nested comptime call stack on `DG-Assert`.
		trace_file = pathlib.Path(directory) / "trace_fail.doir"
		trace_file.write_text(
			"inner : (x: std.u64) -> std.u64 = {\n"
			"\tz : std.u64 = 0\n"
			"\tok : std.u1 = std.integer.is_greater(x, z)\n"
			"\tmsg : std.null_terminated_string = \"must be positive\"\n"
			"\t_ : void = std.diagnostics.assert(ok, msg)\n"
			"\t_ : _ = std.return(x)\n"
			"}\n"
			"middle : (x: std.u64) -> std.u64 = {\n"
			"\tr : std.u64 = inner(x)\n"
			"\t_ : _ = std.return(r)\n"
			"}\n"
			"outer : (x: std.u64) -> std.u64 = {\n"
			"\tr : std.u64 = middle(x)\n"
			"\t_ : _ = std.return(r)\n"
			"}\n"
			"bad_in : std.u64 = 0\n"
			"bad_out : std.u64 = outer(bad_in)\n",
			encoding="utf-8",
		)
		no_trace = subprocess.run([str(DOIR), "check", str(trace_file)], cwd=directory, capture_output=True, text=True, timeout=60)
		if no_trace.returncode == 0:
			return ["trace_fail.doir unexpectedly passed without --trace-comptime"]
		if "in comptime call to" in no_trace.stderr:
			return [f"check without --trace-comptime unexpectedly emitted trace:\n{no_trace.stderr}"]
		with_trace = subprocess.run([str(DOIR), "check", "--trace-comptime", str(trace_file)], cwd=directory, capture_output=True, text=True, timeout=60)
		if with_trace.returncode == 0:
			return ["trace_fail.doir unexpectedly passed with --trace-comptime"]
		for frame in ("in comptime call to `inner`", "in comptime call to `middle`", "in comptime call to `outer`"):
			if frame not in with_trace.stderr:
				return [f"--trace-comptime missing `{frame}`:\n{with_trace.stderr}"]
	return []


def check_inline_asm():
	"""Builds `inline_asm.doir`, checks inline-asm opcodes and zero-push div/shift disassembly, and runs it."""
	source = NATIVE_DIR / "inline_asm.doir"
	with tempfile.TemporaryDirectory() as directory:
		built = build_program(source, directory)
		if built.returncode != 0:
			return [f"inline_asm.doir: build failed (exit {built.returncode}): {built.stderr.strip()}"]
		binary = pathlib.Path(directory) / "program"
		if not binary.exists():
			return ["inline_asm.doir: build produced no `program` ELF artifact"]
		problems = check_readelf(binary, expect_dynamic=True, required_symbols=("exit",))
		if problems:
			return problems
		problems = check_disasm_opcodes(
			binary,
			required_opcodes=("rdtsc", "cpuid", "pause", "mfence", "lfence", "sfence", "syscall", "idiv"),
		)
		if problems:
			return problems
		objdump = shutil.which("objdump")
		if objdump is not None:
			ran = subprocess.run([objdump, "-d", str(binary)], capture_output=True, text=True, timeout=60)
			if ran.returncode != 0:
				return [f"inline_asm.doir: `objdump -d` failed: {ran.stderr.strip()}"]
			lines = ran.stdout.splitlines()
			idiv_indices = [i for i, line in enumerate(lines) if "\tidiv" in line]
			shl_indices = [i for i, line in enumerate(lines) if "\tshl" in line and "%cl" in line]
			if not idiv_indices or not shl_indices:
				return ["inline_asm.doir: expected `idiv` and `shl %cl` instructions in disassembly"]
			for idx in idiv_indices + shl_indices:
				window = lines[max(0, idx - 3) : min(len(lines), idx + 3)]
				bad = [line for line in window if "\tpush" in line or "\tpop" in line]
				if bad:
					return [f"inline_asm.doir: unexpected stack push/pop adjacent to div/shift: {bad}"]
		if can_execute_linux_x64():
			os.chmod(binary, 0o755)
			ran = subprocess.run([str(binary)], capture_output=True, text=True, timeout=30)
			if ran.returncode != 0:
				return [f"inline_asm.doir: expected exit 0, got {ran.returncode} (stdout={ran.stdout!r}, stderr={ran.stderr!r})"]
			if ran.stdout != "inline_asm ok\n":
				return [f"inline_asm.doir: expected stdout 'inline_asm ok\\n', got {ran.stdout!r}"]
	return []


def check_strict_tail_and_naked():
	"""Verifies `naked`, `no_red_zone`, valid 6-reg `tail`, and hard compile errors on ineligible `tail`/`naked`."""
	problems = check_linux_elf("strict_tail_and_naked.doir", "strict_tail_and_naked ok\n", 0, ("write", "exit"))
	if problems:
		return problems
	with tempfile.TemporaryDirectory() as directory:
		d = pathlib.Path(directory)
		# Verify `naked_add` in an ELF `.o` emits zero `push %rbp` / `pop %rbp` prologue/epilogue instructions.
		naked_src = d / "naked_obj.doir"
		naked_src.write_text(
			"export naked_add : (a: std.u64, b: std.u64) -> std.u64 = {\n"
			"\ts : std.u64 = std.integer.add(a, b)\n"
			"\t_ : void = x64.ret_u64(s)\n"
			"\t_ : void = std.unreachable()\n"
			"}\n"
			"_ : _ = std.functions.mark_naked(naked_add)\n",
			encoding="utf-8",
		)
		build_obj = d / "build_obj.doir"
		out_o = d / "naked_obj.o"
		build_obj.write_text(
			f'src : compiler.byte_pointer = "{naked_src.as_posix()}"\n'
			'out : compiler.byte_pointer = "naked_obj.o"\n'
			"_ : compiler.pointer_sized = compiler.build.object_file(src, targets.x86_linux, out)\n",
			encoding="utf-8",
		)
		built = build_program(build_obj, directory)
		if built.returncode != 0 or not out_o.exists():
			return [f"strict_tail_and_naked: object build failed: {built.stderr.strip()}"]
		objdump = shutil.which("objdump")
		if objdump is not None:
			ran = subprocess.run([objdump, "-d", str(out_o)], capture_output=True, text=True, timeout=30)
			if ran.returncode != 0:
				return [f"strict_tail_and_naked: objdump failed: {ran.stderr.strip()}"]
			if "<naked_add>:" not in ran.stdout:
				return ["strict_tail_and_naked: `<naked_add>:` missing from object disassembly"]
			body = ran.stdout.split("<naked_add>:", 1)[1].split("\n\n", 1)[0]
			if "%rbp" in body:
				return [f"strict_tail_and_naked: `naked_add` unexpectedly emitted frame-pointer ops:\n{body}"]
			if "\tret" not in body:
				return [f"strict_tail_and_naked: `naked_add` missing bare `ret`:\n{body}"]

		# Negative 1: explicit `tail` with 7 GPR arguments (> 6 register slots on SysV) must be a hard `B-Tail:` error.
		bad_tail = d / "bad_tail_7args.doir"
		bad_tail.write_text(
			"sum7 : (a: std.u64, b: std.u64, c: std.u64, d: std.u64, e: std.u64, f: std.u64, g: std.u64) -> std.u64 = {\n"
			"\ts : std.u64 = std.integer.add(a, g)\n"
			"\t_ : _ = std.return(s)\n"
			"}\n"
			"bad : (a: std.u64, b: std.u64, c: std.u64, d: std.u64, e: std.u64, f: std.u64, g: std.u64) -> std.u64 = {\n"
			"\t_ : std.u64 = tail sum7(a, b, c, d, e, f, g)\n"
			"}\n"
			"c1 : std.u64 = 1\n"
			"v : std.u64 = std.comptime_to_runtime(c1)\n"
			"r : std.u64 = bad(v, v, v, v, v, v, v)\n"
			"rc : std.u8 = std.numbers.truncate(r)\n"
			"_ : void = std.os.process.exit(rc)\n",
			encoding="utf-8",
		)
		res_tail = build_program(bad_tail, directory)
		if res_tail.returncode == 0 or "B-Tail:" not in res_tail.stderr:
			return [f"strict_tail_and_naked: expected `B-Tail:` error for 7-arg tail call, got rc={res_tail.returncode}, stderr={res_tail.stderr.strip()}"]

		# Negative 2: `std.return` inside a `naked` function must fail with `B-Naked:`.
		bad_naked_ret = d / "bad_naked_ret.doir"
		bad_naked_ret.write_text(
			"export bad_n : (a: std.u64) -> std.u64 = {\n"
			"\t_ : _ = std.return(a)\n"
			"}\n"
			"_ : _ = std.functions.mark_naked(bad_n)\n"
			"c1 : std.u64 = 1\n"
			"v : std.u64 = std.comptime_to_runtime(c1)\n"
			"r : std.u64 = bad_n(v)\n"
			"rc : std.u8 = std.numbers.truncate(r)\n"
			"_ : void = std.os.process.exit(rc)\n",
			encoding="utf-8",
		)
		res_nret = build_program(bad_naked_ret, directory)
		if res_nret.returncode == 0 or "B-Naked:" not in res_nret.stderr:
			return [f"strict_tail_and_naked: expected `B-Naked:` error for std.return in naked fn, got rc={res_nret.returncode}, stderr={res_nret.stderr.strip()}"]

		# Negative 3: `std.stack.allocate` inside a `naked` function must fail with `B-Naked:`.
		bad_naked_stack = d / "bad_naked_stack.doir"
		bad_naked_stack.write_text(
			"u64_ptr : type = std.types.pointer(std.u64)\n"
			"export bad_ns : (a: std.u64) -> std.u64 = {\n"
			"\tslot : u64_ptr = std.stack.allocate(std.u64)\n"
			"\t_ : std.u64 = std.pointers.store(slot, a)\n"
			"\tv : std.u64 = std.pointers.load(slot)\n"
			"\t_ : void = x64.ret_u64(v)\n"
			"\t_ : void = std.unreachable()\n"
			"}\n"
			"_ : _ = std.functions.mark_naked(bad_ns)\n"
			"c1 : std.u64 = 1\n"
			"v : std.u64 = std.comptime_to_runtime(c1)\n"
			"r : std.u64 = bad_ns(v)\n"
			"rc : std.u8 = std.numbers.truncate(r)\n"
			"_ : void = std.os.process.exit(rc)\n",
			encoding="utf-8",
		)
		res_nstack = build_program(bad_naked_stack, directory)
		if res_nstack.returncode == 0 or "B-Naked:" not in res_nstack.stderr:
			return [f"strict_tail_and_naked: expected `B-Naked:` error for stack.allocate in naked fn, got rc={res_nstack.returncode}, stderr={res_nstack.stderr.strip()}"]
	return []


def main():
	if not DOIR.exists():
		print(f"native_run: {DOIR} is missing; build it with `dub build --config=doir --compiler=ldc2`", file=sys.stderr)
		return 1
	checks = [
		("hello.doir", lambda: check_linux_elf("hello.doir", "hello from DOIR\n", 42, ("write", "exit"))),
		("calls.doir", lambda: check_linux_elf("calls.doir", "calls ok\n", 209, ("write", "exit"))),
		("compute.doir", lambda: check_linux_elf("compute.doir", "compute ok\n", 134, ("write", "exit"))),
		("imports.doir", lambda: check_linux_elf("imports.doir", "imports ok\n", 190, ("write", "exit"))),
		("defer.doir", lambda: check_linux_elf("defer.doir", "defer ok\n", 0, ("write", "exit"))),
		("stack_fat_loops.doir", lambda: check_linux_elf("stack_fat_loops.doir", "stack_fat_loops ok\n", 0, ("write", "exit"))),
		("move_and_project.doir", lambda: check_linux_elf("move_and_project.doir", "move_and_project ok\n", 0, ("write", "exit"))),
		("phase4c_slices_equals_defer.doir", lambda: check_linux_elf("phase4c_slices_equals_defer.doir", "phase4c ok\n", 0, ("write", "exit"))),
		("lowlevel_primitives.doir", lambda: check_linux_elf("lowlevel_primitives.doir", "lowlevel_primitives ok\n", 0, ("write", "exit"), required_opcodes=("bswap", "bsr", "bsf", "prefetcht0"))),
		("inline_asm.doir", check_inline_asm),
		("strict_tail_and_naked (1.3)", check_strict_tail_and_naked),
		("custom_sections (ELF/.o/flat)", check_custom_sections),
		("defer_unwind .o/.so/C", check_defer_unwind),
		("optimize.doir", lambda: check_linux_elf("optimize.doir", "optimize ok\n", 0, ("write", "exit"))),
		("atomics.doir", lambda: check_linux_elf("atomics.doir", "atomics ok\n", 0, ("write", "exit"), required_opcodes=("cmpxchg16b", "mfence"), required_cpu_flags=("cx16",))),
		("tls.doir", lambda: check_linux_elf("tls.doir", "tls ok\n", 0, ("write", "exit", "pthread_create", "pthread_join"), expect_tls=True)),
		("align.doir", lambda: check_linux_elf("align.doir", "align ok\n", 0, ("write", "exit"), expect_tls=True)),
		("compiles.doir", lambda: check_linux_elf("compiles.doir", "compiles ok\n", 0, ("write", "exit"))),
		("extern_libc_stdout.doir", lambda: check_linux_elf("extern_libc_stdout.doir", "stdout ok\n", 0, ("stdout", "fwrite", "fflush", "exit"))),
		("extern_globals_lib.doir", check_extern_globals),
		("static_relocs PIE/static", check_static_relocs_pie_and_static),
		("static_relocs .o/.so/negatives", check_static_relocs_lib_and_negatives),
		("variadic.doir", lambda: check_linux_elf("variadic.doir", "variadic ok\n", 0, ("vsnprintf", "strcmp", "write", "exit"))),
		("variadic .o/.so/negatives", check_variadic_lib_and_negatives),
		("wide_numbers.doir", lambda: check_linux_elf("wide_numbers.doir", "wide_numbers ok\n", 0, ("write", "exit"))),
		("wide_abi .o/.so/T-Optional", check_wide_abi_and_optional),
		("fp_tail.doir", lambda: check_linux_elf("fp_tail.doir", "fp_tail ok\n", 0, ("write", "exit"))),
		("sysv_abi.doir", check_sysv_abi),
		("phase0a_regressions.doir", check_phase0a_regressions),
		("multipath_lib.doir", lambda: check_linux_elf("multipath_lib.doir", "multipath ok\n", 0, ("write", "exit", "dlopen", "dlsym"))),
		("build_script.doir", check_build_script_and_linking),
		("build_script_opt.doir", check_build_script_optimize),
		("higher_half_elf.doir", check_higher_half_elf),
		("dwarf_debug.doir", check_dwarf_debug),
		("builtin.doir & overlay", check_builtin_registry_and_overlay),
		("Wave B seams (regalloc & relocs)", check_wave_b_seams),
		("--debug-print", check_debug_print),
		("--emit-ir & --trace-comptime", check_emit_ir_and_trace_comptime),
		("simd.doir", lambda: check_linux_elf("simd.doir", "simd ok\n", 42, ("write", "exit"), forbidden_opcodes=("pshufb", "pmulld", "pcmpeqq", "vfmadd213ps", "vfmadd213pd", "vcvtph2ps", "vcvtps2ph"))),
		("simd_features.doir", lambda: check_linux_elf("simd_features.doir", "simd features ok\n", 42, ("write", "exit"), required_opcodes=("pshufb", "pmulld", "pcmpeqq", "vfmadd213ps", "vfmadd213pd", "vcvtph2ps", "vcvtps2ph"), required_cpu_flags=("ssse3", "sse4_1", "fma", "f16c"))),
		("freestanding_elf.doir", check_freestanding_elf),
		("freestanding_hex/flat parity", check_hex_flat_parity),
		("reject_linux_flat.doir", check_reject_linux_flat),
	]
	failed = 0
	for label, run_check in checks:
		problems = run_check()
		if problems:
			failed += 1
			for problem in problems:
				print(problem)
	mode = "built, readelf-checked, and executed natively" if can_execute_linux_x64() else "built and inspected (native Linux x86-64 execution skipped on this host)"
	print(f"native_run: {len(checks) - failed}/{len(checks)} native checks passed ({mode})")
	return 1 if failed else 0


if __name__ == "__main__":
	sys.exit(main())
