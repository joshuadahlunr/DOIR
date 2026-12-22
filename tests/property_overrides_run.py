#!/usr/bin/env python3
"""End-to-end verification of namespace and function property overrides (`AT-Inherit`, `ABI-Override`, `ABI-Ptr`, `SYM-Mangle`).

Covers:
1. Cross-ABI native Linux x86-64 execution mixing System V AMD64 and `preserve_xmm` (`x86_linux_backend.abis.preserve_xmm`),
   including 6-argument calls (stack overflow arguments), unified positional int/float slots, `std.stack.allocate`,
   bidirectional SysV <-> preserve_xmm callbacks with register pressure across calls, `std.functions.reset_abi`, ABI-carrying
   `std.types.function_pointer` indirect calls (`FP-Call`), `--debug-print`, warm `.doir-cache` backend replay, and
   `H-Det` byte parity between `--comptime-host=jit` and `--comptime-host=mizu`.
2. Negative compile-time diagnostics rejecting ABI-mismatched `function_pointer` conversions (`ABI-Ptr`) and explicit
   cross-ABI `tail` calls (`ABI-Override`).
3. Pure-DOIR symbol mangler hooks (`SYM-Mangle`): function manglers, namespace-object `mangle` hooks, nested lexical
   overrides, `std.symbols.set_unmangled`, explicit `std.symbols.set_symbol_name` precedence, ELF `readelf --syms`
   checks (`.o` via `compiler.build.object_file` and C driver link), `H-Det` parity, and invalid-mangler diagnostics.
4. Inherited `LinkerMetadata` (field-by-field merge + `set_strong` / `visibility_default` reset sentinels),
   `ExceptionPersonality` (`.eh_frame` CIE personality), `BlockPasses` (`OPT-Block`), and opt-in user attributes
   (`std.attributes.set_inheritable` / `has_effective` / `get_effective`, with direct `has` remaining strictly local).
5. Portable C11 backend emitting `DOIR_ABI_SYSV`, inherited visibility/weakness, and mangled names,
   verified with strict `cc -std=c11 -O2 -Wall -Wextra -Werror`, execution, and `H-Det` parity.
"""

import os
import pathlib
import platform
import shutil
import stat
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
DOIR = ROOT / "bin" / "doir"


def can_execute_linux_x64():
	return sys.platform.startswith("linux") and platform.machine().lower() in ("x86_64", "amd64")


def find_cc():
	for candidate in ("cc", "clang", "gcc"):
		found = shutil.which(candidate)
		if found:
			return found
	return None


def find_readelf():
	for candidate in ("readelf", "llvm-readelf"):
		found = shutil.which(candidate)
		if found:
			return found
	return None


def run_doir(args, cwd, timeout=120):
	return subprocess.run([str(DOIR), *args], cwd=cwd, capture_output=True, text=True, timeout=timeout)


def write_object_build_script(root_dir, lib_filename, obj_filename, script_name="build_obj.doir"):
	"""Writes a DOIR build script emitting `obj_filename` from `lib_filename` using builtin `targets.x86_linux`."""
	script_path = root_dir / script_name
	script_path.write_text(
		f'lib_src : compiler.byte_pointer = "{lib_filename}"\n'
		f'obj_out : compiler.byte_pointer = "{obj_filename}"\n'
		f'_ : compiler.pointer_sized = compiler.build.object_file(lib_src, targets.x86_linux, obj_out)\n',
		encoding="utf-8",
	)
	return script_path


def check_cross_abi_native_and_warm_cache():
	"""Verifies SysV <-> preserve_xmm cross-ABI calls, ABI function pointers, --debug-print, warm backend cache replay, and H-Det."""
	source = """\
u64_ptr : type = std.types.pointer(std.u64)

// System V helper with 7 integer args (7th on stack) + 2 float args.
sysv_mix_t : type = (a: std.u64, b: std.u64, c: std.u64, d: std.u64, e: std.u64, f: std.u64, g: std.u64, x: std.f64, y: std.f64) -> std.u64
_ : type = std.functions.never_inline(sysv_mix_t)
_ : type = std.types.never_comptime(sysv_mix_t)
sysv_mix : sysv_mix_t = {
	s1 : std.u64 = std.integer.add(a, b)
	s2 : std.u64 = std.integer.add(c, d)
	s3 : std.u64 = std.integer.add(e, f)
	s4 : std.u64 = std.integer.add(s1, s2)
	s5 : std.u64 = std.integer.add(s3, g)
	si : std.u64 = std.integer.add(s4, s5)
	sf : std.f64 = std.float.add(x, y)
	fu : std.u64 = std.numbers.float_convert(sf)
	out : std.u64 = std.integer.add(si, fu)
	_ : _ = std.return(out)
}

// ABI-carrying function pointer type for a 6-arg preserve_xmm function (`ABI-Ptr`).
alt_sum6_t : type = (a: std.u64, b: std.u64, c: std.u64, d: std.u64, e: std.u64, f: std.u64) -> std.u64
_ : type = std.functions.set_abi(alt_sum6_t, x86_linux_backend.abis.preserve_xmm)
alt_sum6_ptr : type = std.types.function_pointer(alt_sum6_t)

// Namespace overridden to `preserve_xmm` calling convention (`ABI-Override`, `AT-Inherit`).
alt_api : namespace = {
	// 6 integer arguments: rcx, rdx, r8, r9 + 2 stack arguments, plus local stack slot.
	sum6_t : type = (a: std.u64, b: std.u64, c: std.u64, d: std.u64, e: std.u64, f: std.u64) -> std.u64
	_ : type = std.functions.never_inline(sum6_t)
	_ : type = std.types.never_comptime(sum6_t)
	export sum6 : sum6_t = {
		slot : u64_ptr = std.stack.allocate(std.u64)
		ab : std.u64 = std.integer.add(a, b)
		cd : std.u64 = std.integer.add(c, d)
		ef : std.u64 = std.integer.add(e, f)
		_ : std.u64 = std.pointers.store(slot, ef)
		loaded : std.u64 = std.pointers.load(slot)
		p1 : std.u64 = std.integer.add(ab, cd)
		out : std.u64 = std.integer.add(p1, loaded)
		_ : _ = std.return(out)
	}

	// Mixed integer/float arguments testing unified positional slots (rcx, xmm1, r8, xmm3, stack4, stack5).
	mixed_t : type = (a: std.u64, x: std.f64, b: std.u64, y: std.f64, c: std.u64, z: std.f64) -> std.u64
	_ : type = std.functions.never_inline(mixed_t)
	_ : type = std.types.never_comptime(mixed_t)
	export mixed : mixed_t = {
		s1 : std.u64 = std.integer.add(a, b)
		si : std.u64 = std.integer.add(s1, c)
		f1 : std.f64 = std.float.add(x, y)
		sf : std.f64 = std.float.add(f1, z)
		fu : std.u64 = std.numbers.float_convert(sf)
		out : std.u64 = std.integer.add(si, fu)
		_ : _ = std.return(out)
	}

	// Explicitly reset back to default SysV inside the preserve_xmm namespace (`reset_abi`).
	reset_t : type = (a: std.u64, b: std.u64, c: std.u64, d: std.u64, e: std.u64, f: std.u64) -> std.u64
	_ : type = std.functions.never_inline(reset_t)
	_ : type = std.types.never_comptime(reset_t)
	export sysv_inside : reset_t = {
		p1 : std.u64 = std.integer.add(a, b)
		p2 : std.u64 = std.integer.add(c, d)
		p3 : std.u64 = std.integer.add(e, f)
		p4 : std.u64 = std.integer.add(p1, p2)
		out : std.u64 = std.integer.add(p4, p3)
		_ : _ = std.return(out)
	}
	_ : reset_t = std.functions.reset_abi(sysv_inside)

	// preserve_xmm function calling back into SysV (`sysv_mix` & `sysv_inside`) AND indirect preserve_xmm callback while keeping live ints + float across calls.
	roundtrip_t : type = (k1: std.u64, k2: std.u64, k3: std.u64, fv: std.f64, cb: alt_sum6_ptr) -> std.u64
	_ : type = std.functions.never_inline(roundtrip_t)
	_ : type = std.types.never_comptime(roundtrip_t)
	export roundtrip : roundtrip_t = {
		c1_c : std.u64 = 1
		c2_c : std.u64 = 2
		c3_c : std.u64 = 3
		c4_c : std.u64 = 4
		c5_c : std.u64 = 5
		c6_c : std.u64 = 6
		c7_c : std.u64 = 7
		fx_c : std.f64 = 10.0
		fy_c : std.f64 = 20.0
		c1 : std.u64 = std.comptime_to_runtime(c1_c)
		c2 : std.u64 = std.comptime_to_runtime(c2_c)
		c3 : std.u64 = std.comptime_to_runtime(c3_c)
		c4 : std.u64 = std.comptime_to_runtime(c4_c)
		c5 : std.u64 = std.comptime_to_runtime(c5_c)
		c6 : std.u64 = std.comptime_to_runtime(c6_c)
		c7 : std.u64 = std.comptime_to_runtime(c7_c)
		fx : std.f64 = std.comptime_to_runtime(fx_c)
		fy : std.f64 = std.comptime_to_runtime(fy_c)
		// Call SysV function (clobbers rsi/rdi/xmm6..15) while k1, k2, k3, fv, cb remain live!
		r_sysv : std.u64 = sysv_mix(c1, c2, c3, c4, c5, c6, c7, fx, fy)
		// Call reset_abi SysV sibling inside alt_api.
		r_reset : std.u64 = sysv_inside(k1, k2, k3, c4, c5, c6)
		// Indirect call through ABI-carrying preserve_xmm function pointer.
		r_cb : std.u64 = cb(k1, k2, k3, c1, c2, c3)
		// Re-use live float `fv` and integers `k1..k3` after both SysV and preserve_xmm calls.
		fv_u : std.u64 = std.numbers.float_convert(fv)
		t1 : std.u64 = std.integer.add(r_sysv, r_reset)
		t2 : std.u64 = std.integer.add(r_cb, fv_u)
		t3 : std.u64 = std.integer.add(k1, k2)
		t4 : std.u64 = std.integer.add(t3, k3)
		t5 : std.u64 = std.integer.add(t1, t2)
		out : std.u64 = std.integer.add(t5, t4)
		_ : _ = std.return(out)
	}
}
_ : _ = std.functions.set_abi(alt_api, x86_linux_backend.abis.preserve_xmm)

// Keep live SysV values across preserve_xmm calls and validate exact sums.
u1_c : std.u64 = 10
u2_c : std.u64 = 20
u3_c : std.u64 = 30
u4_c : std.u64 = 40
u5_c : std.u64 = 50
u6_c : std.u64 = 60
u1 : std.u64 = std.comptime_to_runtime(u1_c)
u2 : std.u64 = std.comptime_to_runtime(u2_c)
u3 : std.u64 = std.comptime_to_runtime(u3_c)
u4 : std.u64 = std.comptime_to_runtime(u4_c)
u5 : std.u64 = std.comptime_to_runtime(u5_c)
u6 : std.u64 = std.comptime_to_runtime(u6_c)

// 10+20+30+40+50+60 = 210
a_sum6 : std.u64 = alt_api.sum6(u1, u2, u3, u4, u5, u6)
// Indirect call from SysV to preserve_xmm via ABI-carrying function pointer: 10+20+30+40+50+60 = 210
fp_alt_c : alt_sum6_ptr = std.functions.address(alt_api.sum6)
fp_alt : alt_sum6_ptr = std.comptime_to_runtime(fp_alt_c)
a_ind : std.u64 = fp_alt(u1, u2, u3, u4, u5, u6)

// Mixed unified positional slots: 10 + 1.0 + 20 + 2.0 + 30 + 3.0 = 66
f1_c : std.f64 = 1.0
f2_c : std.f64 = 2.0
f3_c : std.f64 = 3.0
f1 : std.f64 = std.comptime_to_runtime(f1_c)
f2 : std.f64 = std.comptime_to_runtime(f2_c)
f3 : std.f64 = std.comptime_to_runtime(f3_c)
a_mix : std.u64 = alt_api.mixed(u1, f1, u2, f2, u3, f3)

// SysV function reset inside preserve_xmm namespace: 10+20+30+40+50+60 = 210
a_rst : std.u64 = alt_api.sysv_inside(u1, u2, u3, u4, u5, u6)

// Roundtrip preserve_xmm -> SysV -> reset_abi -> preserve_xmm indirect:
// r_sysv = 1+2+3+4+5+6+7 + 10 + 20 = 58
// r_reset = 10+20+30 + 4+5+6 = 75
// r_cb = 10+20+30 + 1+2+3 = 66
// fv_u = 9, k1+k2+k3 = 60 => total = 58 + 75 + 66 + 9 + 60 = 268
f9_c : std.f64 = 9.0
f9 : std.f64 = std.comptime_to_runtime(f9_c)
a_rt : std.u64 = alt_api.roundtrip(u1, u2, u3, f9, fp_alt)

// Total expected: 210 + 210 + 66 + 210 + 268 = 964
t1 : std.u64 = std.integer.add(a_sum6, a_ind)
t2 : std.u64 = std.integer.add(a_mix, a_rst)
t3 : std.u64 = std.integer.add(t1, t2)
total : std.u64 = std.integer.add(t3, a_rt)

expected_c : std.u64 = 964
expected : std.u64 = std.comptime_to_runtime(expected_c)
ok : std.u1 = std.integer.is_equal(total, expected)
pass_blk : block = {
	msg_lit : std.byte_pointer = "cross_abi ok\\n"
	msg_static : std.byte_pointer = std.static.allocate_read_only(msg_lit)
	msg : std.byte_pointer = std.comptime_to_runtime(msg_static)
	len_c : std.pointer_sized = 13
	len : std.pointer_sized = std.comptime_to_runtime(len_c)
	stdout : std.pointer_difference = std.os.files.standard_output()
	_ : std.pointer_difference = std.os.files.write(stdout, msg, len)
	z_c : std.u8 = 0
	z : std.u8 = std.comptime_to_runtime(z_c)
	_ : _ = std.block_result(z)
}
fail_blk : block = {
	one_c : std.u8 = 1
	one : std.u8 = std.comptime_to_runtime(one_c)
	_ : _ = std.block_result(one)
}
code : std.u8 = std.if(ok, pass_blk, fail_blk)
_ : void = std.os.process.exit(code)
"""
	with tempfile.TemporaryDirectory() as directory:
		root_dir = pathlib.Path(directory)
		src_path = root_dir / "cross_abi.doir"
		src_path.write_text(source, encoding="utf-8")

		# 1. Verify `--debug-print` surfaces `abi=` and `abi=default` overrides.
		dbg = run_doir(["--debug-print", str(src_path)], cwd=root_dir)
		if dbg.returncode != 0:
			return [f"cross_abi --debug-print failed (exit {dbg.returncode}): {dbg.stderr.strip()}"]
		for token in ("abi=", "abi=default"):
			if token not in dbg.stdout:
				return [f"cross_abi --debug-print missing `{token}`"]

		# 2. Cold build (populates `.doir-cache/_backends/`) and warm build (replays preserve_xmm profile from cache).
		outputs = {}
		for phase, host in (("cold_jit", "jit"), ("warm_jit", "jit"), ("warm_mizu", "mizu")):
			out_bin = root_dir / "program"
			if out_bin.exists():
				out_bin.unlink()
			built = run_doir([f"--comptime-host={host}", str(src_path)], cwd=root_dir)
			if built.returncode != 0:
				return [f"cross_abi ({phase}) failed (exit {built.returncode}): {built.stderr.strip()}"]
			if not out_bin.exists():
				return [f"cross_abi ({phase}) did not write {out_bin}"]
			outputs[phase] = out_bin.read_bytes()
			if can_execute_linux_x64():
				out_bin.chmod(out_bin.stat().st_mode | stat.S_IXUSR)
				ran = subprocess.run([str(out_bin)], capture_output=True, text=True, timeout=30)
				if ran.returncode != 0 or ran.stdout != "cross_abi ok\n":
					return [f"cross_abi ({phase}) execution failed (exit {ran.returncode}): stdout={ran.stdout!r}, stderr={ran.stderr!r}"]

		if outputs["cold_jit"] != outputs["warm_jit"]:
			return [f"cross_abi warm cache replay diverged: cold={len(outputs['cold_jit'])}B vs warm={len(outputs['warm_jit'])}B"]
		if outputs["warm_jit"] != outputs["warm_mizu"]:
			return [f"cross_abi H-Det parity failed: jit={len(outputs['warm_jit'])}B vs mizu={len(outputs['warm_mizu'])}B"]
	return []


def check_abi_negatives():
	"""Verifies ABI-mismatched function pointers (`ABI-Ptr`) and cross-ABI explicit `tail` calls (`ABI-Override`) are rejected."""
	cases = [
		(
			"address_abi_mismatch",
			"ABI-Ptr:",
			"""\
alt_fn_t : type = (x: std.u64) -> std.u64
alt_fn : alt_fn_t = {
	_ : _ = std.return(x)
}
_ : alt_fn_t = std.functions.set_abi(alt_fn, x86_linux_backend.abis.preserve_xmm)
sysv_fn_t : type = (x: std.u64) -> std.u64
sysv_ptr_t : type = std.types.function_pointer(sysv_fn_t)
bad : sysv_ptr_t = std.functions.address(alt_fn)
""",
		),
		(
			"pointer_type_abi_mismatch",
			"type",
			"""\
alt_fn_t : type = (x: std.u64) -> std.u64
_ : type = std.functions.set_abi(alt_fn_t, x86_linux_backend.abis.preserve_xmm)
alt_ptr_t : type = std.types.function_pointer(alt_fn_t)
sysv_fn_t : type = (x: std.u64) -> std.u64
sysv_ptr_t : type = std.types.function_pointer(sysv_fn_t)
alt_fn : alt_fn_t = {
	_ : _ = std.return(x)
}
ap : alt_ptr_t = std.functions.address(alt_fn)
bad : sysv_ptr_t = ap
""",
		),
		(
			"cross_abi_tail_call",
			"ABI-Override:",
			"""\
alt_fn_t : type = (x: std.u64) -> std.u64
_ : type = std.functions.never_inline(alt_fn_t)
_ : type = std.types.never_comptime(alt_fn_t)
alt_fn : alt_fn_t = {
	_ : _ = std.return(x)
}
_ : alt_fn_t = std.functions.set_abi(alt_fn, x86_linux_backend.abis.preserve_xmm)
sysv_caller_t : type = (x: std.u64) -> std.u64
_ : type = std.functions.never_inline(sysv_caller_t)
_ : type = std.types.never_comptime(sysv_caller_t)
sysv_caller : sysv_caller_t = {
	_ : std.u64 = tail alt_fn(x)
}
one_c : std.u64 = 1
one : std.u64 = std.comptime_to_runtime(one_c)
_ : std.u64 = sysv_caller(one)
""",
		),
	]
	with tempfile.TemporaryDirectory() as directory:
		root_dir = pathlib.Path(directory)
		for name, expected_diag, source in cases:
			sub = root_dir / name
			sub.mkdir()
			src_path = sub / f"{name}.doir"
			src_path.write_text(source, encoding="utf-8")
			res = run_doir([str(src_path)], cwd=sub)
			combined = res.stdout + "\n" + res.stderr
			if res.returncode == 0:
				return [f"negative `{name}` unexpectedly succeeded"]
			if expected_diag.lower() not in combined.lower():
				return [f"negative `{name}` missing `{expected_diag}` in diagnostic:\n{combined.strip()}"]
	return []


def check_mangler_overrides():
	"""Verifies pure-DOIR symbol mangler functions, namespace hooks, set_unmangled, set_symbol_name precedence, and H-Det."""
	lib_source = """\
// Comptime function mangler: `"doir_" ~ parent_name ~ "_" ~ sym_name`.
mangler_t : type = (sym: compiler.entity) -> compiler.byte_pointer
_ : type = compiler.always_comptime(mangler_t)
prefix_mangler : mangler_t = {
	name_fld : compiler.entity = compiler.entity_of(compiler.attributes.core.name.text)
	par_fld : compiler.entity = compiler.entity_of(compiler.attributes.core.parent.block)
	nm_attr : compiler.attributes.core.name = compiler.attributes.get(sym, compiler.attributes.core.id_name)
	nm : compiler.byte_pointer = compiler.field_of(nm_attr, name_fld)
	par_attr : compiler.attributes.core.parent = compiler.attributes.get(sym, compiler.attributes.core.id_parent)
	par : compiler.entity = compiler.field_of(par_attr, par_fld)
	par_nm_attr : compiler.attributes.core.name = compiler.attributes.get(par, compiler.attributes.core.id_name)
	par_nm : compiler.byte_pointer = compiler.field_of(par_nm_attr, name_fld)
	p0 : compiler.byte_pointer = "doir_"
	us : compiler.byte_pointer = "_"
	s1 : compiler.byte_pointer = compiler.builder.string_concat(p0, par_nm)
	s2 : compiler.byte_pointer = compiler.builder.string_concat(s1, us)
	out : compiler.byte_pointer = compiler.builder.string_concat(s2, nm)
	_ : _ = std.return(out)
}

// Namespace mangler exporting `mangle`.
custom_mangler : namespace = {
	export mangle : mangler_t = {
		name_fld : compiler.entity = compiler.entity_of(compiler.attributes.core.name.text)
		nm_attr : compiler.attributes.core.name = compiler.attributes.get(sym, compiler.attributes.core.id_name)
		nm : compiler.byte_pointer = compiler.field_of(nm_attr, name_fld)
		pfx : compiler.byte_pointer = "custom_"
		out : compiler.byte_pointer = compiler.builder.string_concat(pfx, nm)
		_ : _ = std.return(out)
	}
}

unary_t : type = (x: std.u64) -> std.u64
_ : type = std.functions.never_inline(unary_t)
_ : type = std.types.never_comptime(unary_t)

export lib : namespace = {
	export alpha : unary_t = {
		one_c : std.u64 = 1
		one : std.u64 = std.comptime_to_runtime(one_c)
		out : std.u64 = std.integer.add(x, one)
		_ : _ = std.return(out)
	}

	export explicit_sym : unary_t = {
		two_c : std.u64 = 2
		two : std.u64 = std.comptime_to_runtime(two_c)
		out : std.u64 = std.integer.add(x, two)
		_ : _ = std.return(out)
	}
	pinned_name : std.null_terminated_string = "pinned_explicit"
	_ : unary_t = std.symbols.set_symbol_name(explicit_sym, pinned_name)

	export raw_sym : unary_t = {
		three_c : std.u64 = 3
		three : std.u64 = std.comptime_to_runtime(three_c)
		out : std.u64 = std.integer.add(x, three)
		_ : _ = std.return(out)
	}
	_ : unary_t = std.symbols.set_unmangled(raw_sym)

	export inner : namespace = {
		export beta : unary_t = {
			four_c : std.u64 = 4
			four : std.u64 = std.comptime_to_runtime(four_c)
			out : std.u64 = std.integer.add(x, four)
			_ : _ = std.return(out)
		}
	}
	_ : _ = std.symbols.set_mangler(inner, custom_mangler)
}
_ : _ = std.symbols.set_mangler(lib, prefix_mangler)
"""
	with tempfile.TemporaryDirectory() as directory:
		root_dir = pathlib.Path(directory)
		(root_dir / "mangle_lib.doir").write_text(lib_source, encoding="utf-8")

		# Build `.o` with both `jit` and `mizu` via `compiler.build.object_file` to verify `H-Det` parity and inspect ELF symbols.
		objs = {}
		for host in ("jit", "mizu"):
			obj_name = f"mangle_{host}.o"
			script = write_object_build_script(root_dir, "mangle_lib.doir", obj_name, f"build_{host}.doir")
			res = run_doir([f"--comptime-host={host}", str(script)], cwd=root_dir)
			if res.returncode != 0:
				return [f"mangler ({host}) failed (exit {res.returncode}): {res.stderr.strip()}"]
			obj_path = root_dir / obj_name
			if not obj_path.exists():
				return [f"mangler ({host}) did not write {obj_name}"]
			objs[host] = obj_path.read_bytes()
		if objs["jit"] != objs["mizu"]:
			return [f"mangler H-Det parity failed: jit={len(objs['jit'])}B vs mizu={len(objs['mizu'])}B"]

		readelf = find_readelf()
		if readelf:
			syms = subprocess.run([readelf, "-Ws", str(root_dir / "mangle_jit.o")], capture_output=True, text=True, timeout=30)
			if syms.returncode != 0:
				return [f"readelf -Ws failed: {syms.stderr.strip()}"]
			for expected_sym in ("doir_lib_alpha", "pinned_explicit", "raw_sym", "custom_beta"):
				if expected_sym not in syms.stdout:
					return [f"mangle_jit.o missing symbol `{expected_sym}`:\n{syms.stdout}"]

		# Link with a C driver calling the mangled symbols natively!
		cc = find_cc()
		if cc and can_execute_linux_x64():
			driver = root_dir / "driver.c"
			driver.write_text(
				"#include <stdint.h>\n"
				"extern uint64_t doir_lib_alpha(uint64_t);\n"
				"extern uint64_t pinned_explicit(uint64_t);\n"
				"extern uint64_t raw_sym(uint64_t);\n"
				"extern uint64_t custom_beta(uint64_t);\n"
				"int main(void) {\n"
				"\tuint64_t total = doir_lib_alpha(10) + pinned_explicit(10) + raw_sym(10) + custom_beta(10);\n"
				"\treturn total == 50 ? 0 : 1;\n"
				"}\n",
				encoding="utf-8",
			)
			exe = root_dir / "mangle_driver"
			link = subprocess.run([cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", str(driver), str(root_dir / "mangle_jit.o"), "-o", str(exe)], capture_output=True, text=True, timeout=30)
			if link.returncode != 0:
				return [f"mangler C link failed:\n{link.stderr.strip()}"]
			ran = subprocess.run([str(exe)], capture_output=True, text=True, timeout=30)
			if ran.returncode != 0:
				return [f"mangler C driver exited {ran.returncode}"]

		# Negative check: invalid mangler namespace (missing `mangle`) must report `SYM-Mangle:`.
		(root_dir / "bad_mangler.doir").write_text(
			"empty_ns : namespace = {}\n"
			"fn_t : type = (x: std.u64) -> std.u64\n"
			"_ : type = std.types.never_comptime(fn_t)\n"
			"export f : fn_t = { _ : _ = std.return(x) ; }\n"
			"_ : fn_t = std.symbols.set_mangler(f, empty_ns)\n",
			encoding="utf-8",
		)
		bad_script = write_object_build_script(root_dir, "bad_mangler.doir", "bad.o", "build_bad.doir")
		bad_res = run_doir([str(bad_script)], cwd=root_dir)
		combined = bad_res.stdout + "\n" + bad_res.stderr
		if bad_res.returncode == 0 or "SYM-Mangle:" not in combined:
			return [f"invalid mangler expected SYM-Mangle diagnostic, got exit={bad_res.returncode}:\n{combined.strip()}"]
	return []


def check_inherited_metadata_and_user_attrs():
	"""Verifies inherited LinkerMetadata (field merge + strong/default resets), ExceptionPersonality, BlockPasses, and user attributes."""
	source = """\
MyMeta : type = {
	tag : compiler.u64
}
_ : type = std.attributes.set_inheritable(MyMeta)

LocalOnly : type = {
	v : compiler.u64
}

pers_t : type = (version: std.i32, actions: std.i32, exc_class: std.u64, exc_obj: std.byte_pointer, ctx: std.byte_pointer) -> std.i32
_ : type = std.functions.never_inline(pers_t)
_ : type = std.types.never_comptime(pers_t)
export my_personality : pers_t = {
	zero_c : std.i32 = 0
	zero : std.i32 = std.comptime_to_runtime(zero_c)
	_ : _ = std.return(zero)
}

unary_t : type = (x: std.u64) -> std.u64
_ : type = std.functions.never_inline(unary_t)
_ : type = std.types.never_comptime(unary_t)

export pkg : namespace = {
	export inherited_fn : unary_t = {
		a_c : std.u64 = 10
		b_c : std.u64 = 20
		a : std.u64 = std.comptime_to_runtime(a_c)
		b : std.u64 = std.comptime_to_runtime(b_c)
		c : std.u64 = std.integer.add(a, b)
		out : std.u64 = std.integer.add(x, c)
		_ : _ = std.return(out)
	}

	export strong_default_fn : unary_t = {
		one_c : std.u64 = 1
		one : std.u64 = std.comptime_to_runtime(one_c)
		out : std.u64 = std.integer.add(x, one)
		_ : _ = std.return(out)
	}
	_ : unary_t = std.symbols.set_strong(strong_default_fn)
	_ : unary_t = std.symbols.set_visibility(strong_default_fn, std.symbols.visibility_default)
}

_ : _ = std.symbols.set_weak(pkg)
_ : _ = std.symbols.set_visibility(pkg, std.symbols.visibility_hidden)
grp_name : std.null_terminated_string = "pkg_comdat"
_ : _ = std.symbols.set_section_group(pkg, grp_name)
_ : _ = std.symbols.set_exception_personality(pkg, my_personality)

// Bind a custom pass and attach it via inherited `block_passes` onto `pkg`, clearing it on `strong_default_fn` (`AT-Inherit`, `OPT-Block`).
pass_t : type = (blk: compiler.entity) -> void
_ : type = std.types.always_comptime(pass_t)
ns_pass : pass_t = {
	_ : _ = std.return(std.nothing)
}
ns_pass_name : compiler.byte_pointer = "test_ns_pass"
_ : pass_t = compiler.levels.bind_pass(ns_pass, ns_pass_name)
pkg_e : compiler.entity = compiler.entity_of(pkg)
bp_attr : compiler.attributes.core.block_passes = compiler.attributes.core.block_passes(ns_pass_name)
_ : compiler.attributes.core.block_passes = compiler.attributes.set(pkg_e, compiler.attributes.core.id_block_passes, bp_attr)
strong_e : compiler.entity = compiler.entity_of(pkg.strong_default_fn)
empty_sched : compiler.byte_pointer = ""
clear_bp : compiler.attributes.core.block_passes = compiler.attributes.core.block_passes(empty_sched)
_ : compiler.attributes.core.block_passes = compiler.attributes.set(strong_e, compiler.attributes.core.id_block_passes, clear_bp)

// Attach inheritable user attribute `MyMeta(77)` and non-inheritable `LocalOnly(5)` onto `pkg`.
tag77 : compiler.u64 = 77
m77 : MyMeta = MyMeta(tag77)
_ : MyMeta = std.attributes.set(pkg, MyMeta, m77)
v5 : compiler.u64 = 5
l5 : LocalOnly = LocalOnly(v5)
_ : LocalOnly = std.attributes.set(pkg, LocalOnly, l5)

// Verify local vs effective attribute queries at comptime (`AT-Inherit`).
has_direct_meta : std.u1 = std.attributes.has(pkg.inherited_fn, MyMeta)
not_direct_meta : std.u1 = std.logical_not(has_direct_meta)
msg_direct : std.null_terminated_string = "direct std.attributes.has must stay local"
_ : void = std.diagnostics.assert(not_direct_meta, msg_direct)

has_eff_meta : std.u1 = std.attributes.has_effective(pkg.inherited_fn, MyMeta)
msg_eff : std.null_terminated_string = "std.attributes.has_effective must find inherited MyMeta"
_ : void = std.diagnostics.assert(has_eff_meta, msg_eff)

eff_meta : MyMeta = std.attributes.get_effective(pkg.inherited_fn, MyMeta)
tag_fld : compiler.entity = compiler.entity_of(MyMeta.tag)
eff_tag : compiler.u64 = compiler.field_of(eff_meta, tag_fld)
tag_ok : std.u1 = std.integer.is_equal(eff_tag, tag77)
msg_tag : std.null_terminated_string = "inherited MyMeta.tag must equal 77"
_ : void = std.diagnostics.assert(tag_ok, msg_tag)

has_eff_local : std.u1 = std.attributes.has_effective(pkg.inherited_fn, LocalOnly)
not_eff_local : std.u1 = std.logical_not(has_eff_local)
msg_local : std.null_terminated_string = "non-inheritable LocalOnly must not inherit"
_ : void = std.diagnostics.assert(not_eff_local, msg_local)

// Attach an inheritable attribute to the enclosing file's root scope via `std.this_file()` (`AT-Inherit`).
FileTag : type = {
	code : compiler.u64
}
_ : type = std.attributes.set_inheritable(FileTag)
this_file_scope : std.meta.entity = std.this_file()
code99 : compiler.u64 = 99
ft99 : FileTag = FileTag(code99)
_ : FileTag = std.attributes.set(this_file_scope, FileTag, ft99)
has_file_tag : std.u1 = std.attributes.has_effective(pkg.inherited_fn, FileTag)
msg_file_tag : std.null_terminated_string = "std.this_file() attribute must inherit into nested functions"
_ : void = std.diagnostics.assert(has_file_tag, msg_file_tag)
eff_file_tag : FileTag = std.attributes.get_effective(pkg.inherited_fn, FileTag)
code_fld : compiler.entity = compiler.entity_of(FileTag.code)
eff_code : compiler.u64 = compiler.field_of(eff_file_tag, code_fld)
code_ok : std.u1 = std.integer.is_equal(eff_code, code99)
msg_file_code : std.null_terminated_string = "inherited FileTag.code from std.this_file() must equal 99"
_ : void = std.diagnostics.assert(code_ok, msg_file_code)

// Also verify `std.this_file()` called inside a nested namespace returns the same file root entity.
nested_file_check : namespace = {
	inner_file_scope : std.meta.entity = std.this_file()
	same_file : std.u1 = std.meta.entity_equal(inner_file_scope, this_file_scope)
	msg_same_file : std.null_terminated_string = "std.this_file() inside nested namespace must match file root"
	_ : void = std.diagnostics.assert(same_file, msg_same_file)
}
"""
	with tempfile.TemporaryDirectory() as directory:
		root_dir = pathlib.Path(directory)
		(root_dir / "inherit_meta.doir").write_text(source, encoding="utf-8")
		script = write_object_build_script(root_dir, "inherit_meta.doir", "inherit_meta.o")
		res = run_doir([str(script)], cwd=root_dir)
		if res.returncode != 0:
			return [f"inherit_meta build failed (exit {res.returncode}): {res.stderr.strip()}"]
		obj_path = root_dir / "inherit_meta.o"
		if not obj_path.exists():
			return ["inherit_meta did not emit inherit_meta.o"]

		readelf = find_readelf()
		if readelf:
			syms = subprocess.run([readelf, "-Ws", str(obj_path)], capture_output=True, text=True, timeout=30)
			if syms.returncode != 0:
				return [f"readelf -Ws failed: {syms.stderr.strip()}"]
			inherited_line = next((line for line in syms.stdout.splitlines() if " inherited_fn" in line), None)
			strong_line = next((line for line in syms.stdout.splitlines() if " strong_default_fn" in line), None)
			if not inherited_line:
				return [f"inherit_meta.o missing inherited_fn:\n{syms.stdout}"]
			if "WEAK" not in inherited_line or "HIDDEN" not in inherited_line:
				return [f"inherited_fn expected WEAK + HIDDEN, got: {inherited_line}"]
			if not strong_line:
				return [f"inherit_meta.o missing strong_default_fn:\n{syms.stdout}"]
			if "GLOBAL" not in strong_line or "DEFAULT" not in strong_line:
				return [f"strong_default_fn expected GLOBAL + DEFAULT, got: {strong_line}"]

			groups = subprocess.run([readelf, "-g", str(obj_path)], capture_output=True, text=True, timeout=30)
			if groups.returncode != 0 or "pkg_comdat" not in groups.stdout:
				return [f"inherit_meta.o missing inherited COMDAT group `pkg_comdat`:\n{groups.stdout}\n{groups.stderr}"]

			# Verify `.eh_frame` personality relocation references `my_personality`.
			relocs = subprocess.run([readelf, "-Wr", str(obj_path)], capture_output=True, text=True, timeout=30)
			if relocs.returncode != 0 or "my_personality" not in relocs.stdout:
				return [f"inherit_meta.o .eh_frame missing inherited `my_personality` relocation:\n{relocs.stdout}"]
	return []


def check_c11_overrides():
	"""Verifies C11 backend honors ABI overrides (`DOIR_ABI_SYSV`), inherited LinkerMetadata, manglers, and H-Det."""
	source = """\
mangler_t : type = (sym: compiler.entity) -> compiler.byte_pointer
_ : type = compiler.always_comptime(mangler_t)
c_mangler : mangler_t = {
	name_fld : compiler.entity = compiler.entity_of(compiler.attributes.core.name.text)
	nm_attr : compiler.attributes.core.name = compiler.attributes.get(sym, compiler.attributes.core.id_name)
	nm : compiler.byte_pointer = compiler.field_of(nm_attr, name_fld)
	pfx : compiler.byte_pointer = "c11_m_"
	out : compiler.byte_pointer = compiler.builder.string_concat(pfx, nm)
	_ : _ = std.return(out)
}

unary_t : type = (x: std.u64) -> std.u64
_ : type = std.functions.never_inline(unary_t)
_ : type = std.types.never_comptime(unary_t)

ov_ns : namespace = {
	export add_default : unary_t = {
		ten_c : std.u64 = 10
		ten : std.u64 = std.comptime_to_runtime(ten_c)
		out : std.u64 = std.integer.add(x, ten)
		_ : _ = std.return(out)
	}
	export add_sysv : unary_t = {
		twenty_c : std.u64 = 20
		twenty : std.u64 = std.comptime_to_runtime(twenty_c)
		out : std.u64 = std.integer.add(x, twenty)
		_ : _ = std.return(out)
	}
	_ : unary_t = std.functions.set_abi(add_sysv, c11_backend.abis.sysv)
}
_ : _ = std.symbols.set_mangler(ov_ns, c_mangler)
_ : _ = std.symbols.set_visibility(ov_ns, std.symbols.visibility_hidden)

five_c : std.u64 = 5
five : std.u64 = std.comptime_to_runtime(five_c)
r1 : std.u64 = ov_ns.add_default(five)
r2 : std.u64 = ov_ns.add_sysv(r1)
expected_c : std.u64 = 35
expected : std.u64 = std.comptime_to_runtime(expected_c)
ok : std.u1 = std.integer.is_equal(r2, expected)
yes_blk : block = {
	msg_lit : std.byte_pointer = "c11_ov ok\\n"
	msg_static : std.byte_pointer = std.static.allocate_read_only(msg_lit)
	msg : std.byte_pointer = std.comptime_to_runtime(msg_static)
	len_c : std.pointer_sized = 10
	len : std.pointer_sized = std.comptime_to_runtime(len_c)
	stdout : std.pointer_difference = std.os.files.standard_output()
	_ : std.pointer_difference = std.os.files.write(stdout, msg, len)
	z_c : std.u8 = 0
	z : std.u8 = std.comptime_to_runtime(z_c)
	_ : _ = std.block_result(z)
}
no_blk : block = {
	one_c : std.u8 = 1
	one : std.u8 = std.comptime_to_runtime(one_c)
	_ : _ = std.block_result(one)
}
code : std.u8 = std.if(ok, yes_blk, no_blk)
_ : void = std.os.process.exit(code)
"""
	with tempfile.TemporaryDirectory() as directory:
		root_dir = pathlib.Path(directory)
		(root_dir / "c11_overrides.doir").write_text(source, encoding="utf-8")
		c_build = root_dir / "build_c11.doir"
		c_build.write_text(
			'src : compiler.byte_pointer = "c11_overrides.doir"\n'
			'out : compiler.byte_pointer = "program.c"\n'
			'_ : compiler.pointer_sized = compiler.build.executable(src, targets.c11, out)\n',
			encoding="utf-8",
		)

		c_outputs = {}
		for host in ("jit", "mizu"):
			c_file = root_dir / "program.c"
			if c_file.exists():
				c_file.unlink()
			res = run_doir([f"--comptime-host={host}", str(c_build)], cwd=root_dir)
			if res.returncode != 0:
				return [f"c11_overrides ({host}) failed (exit {res.returncode}): {res.stderr.strip()}"]
			if not c_file.exists():
				return [f"c11_overrides ({host}) missing program.c"]
			c_outputs[host] = c_file.read_text(encoding="utf-8")

		if c_outputs["jit"] != c_outputs["mizu"]:
			return ["c11_overrides H-Det parity failed between jit and mizu"]

		c_text = c_outputs["jit"]
		for token in ("DOIR_ABI_SYSV", "DOIR_VIS_HIDDEN", "c11_m_add_default", "c11_m_add_sysv"):
			if token not in c_text:
				return [f"c11_overrides program.c missing `{token}`:\n{c_text[:2000]}"]

		cc = find_cc()
		if cc and can_execute_linux_x64():
			exe = root_dir / "c11_overrides_bin"
			comp = subprocess.run([cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", str(root_dir / "program.c"), "-o", str(exe)], capture_output=True, text=True, timeout=30)
			if comp.returncode != 0:
				return [f"c11_overrides C compile failed:\n{comp.stderr.strip()}"]
			ran = subprocess.run([str(exe)], capture_output=True, text=True, timeout=30)
			if ran.returncode != 0 or ran.stdout != "c11_ov ok\n":
				return [f"c11_overrides run failed (exit {ran.returncode}): stdout={ran.stdout!r}"]
	return []


def check_itanium_mangler_alias_used_and_complex():
	"""Verifies entity-driven `machine.cxx_mangle`, `std.symbols.{set_alias, mark_used}`, `std.complex.*` (Annex G), and `std.diagnostics.runtime_assert` with `H-Det` parity."""
	lib_source = """\
export math : namespace = {
	add_t : type = (a: std.i32, b: std.i32) -> std.i32
	_ : type = std.functions.never_inline(add_t)
	_ : type = std.types.never_comptime(add_t)
	export add : add_t = {
		s : std.i32 = std.integer.add(a, b)
		_ : _ = std.return(s)
	}

	scale_t : type = (x: std.f64) -> std.f64
	_ : type = std.functions.never_inline(scale_t)
	_ : type = std.types.never_comptime(scale_t)
	export scale : scale_t = {
		two_c : std.f64 = 2.0
		two : std.f64 = std.comptime_to_runtime(two_c)
		p : std.f64 = std.float.multiply(x, two)
		_ : _ = std.return(p)
	}

	i32_ptr : type = std.types.pointer(std.i32)
	export counter : i32_ptr = std.static.allocate(std.i32)
}
_ : _ = std.symbols.set_mangler(math, machine.cxx_mangle)

kept_t : type = () -> std.i32
_ : type = std.functions.never_inline(kept_t)
_ : type = std.types.never_comptime(kept_t)
kept_unused : kept_t = {
	c99 : std.i32 = 99
	r99 : std.i32 = std.comptime_to_runtime(c99)
	_ : _ = std.return(r99)
}
_ : _ = std.symbols.mark_used(kept_unused)

export real_fn : kept_t = {
	c42 : std.i32 = 42
	r42 : std.i32 = std.comptime_to_runtime(c42)
	_ : _ = std.return(r42)
}
export alias_fn : kept_t
alias_tgt : std.null_terminated_string = "real_fn"
_ : _ = std.symbols.set_alias(alias_fn, alias_tgt)
"""
	exe_source = """\
cd_t : type = {
	re : std.f64
	im : std.f64
}
_ : type = std.types.complex(cd_t)

big_c : std.f64 = 1.0e200
big : std.f64 = std.comptime_to_runtime(big_c)
z : cd_t = std.complex.make(big, big)
q : cd_t = std.complex.div(z, z)
qr : std.f64 = std.complex.real(q)
qi : std.f64 = std.complex.imag(q)
one_c : std.f64 = 1.0
one : std.f64 = std.comptime_to_runtime(one_c)
zero_c : std.f64 = 0.0
zero : std.f64 = std.comptime_to_runtime(zero_c)
ok_r : std.u1 = std.float.is_equal(qr, one)
ok_i : std.u1 = std.float.is_equal(qi, zero)
ok_q : std.u1 = std.logical_and(ok_r, ok_i)
msg_lit : std.null_terminated_string = "complex div failed"
msg_s : std.byte_pointer = std.static.allocate_read_only(msg_lit)
msg : std.byte_pointer = std.comptime_to_runtime(msg_s)
_ : void = std.diagnostics.runtime_assert(ok_q, msg)

z_code_c : std.u8 = 0
z_code : std.u8 = std.comptime_to_runtime(z_code_c)
_ : void = std.os.process.exit(z_code)
"""
	with tempfile.TemporaryDirectory() as directory:
		root_dir = pathlib.Path(directory)
		(root_dir / "itanium_lib.doir").write_text(lib_source, encoding="utf-8")
		script = write_object_build_script(root_dir, "itanium_lib.doir", "itanium_lib.o")
		obj_bytes = {}
		for host in ("jit", "mizu"):
			obj_path = root_dir / "itanium_lib.o"
			if obj_path.exists():
				obj_path.unlink()
			res = run_doir([f"--comptime-host={host}", str(script)], cwd=root_dir)
			if res.returncode != 0:
				return [f"itanium_lib ({host}) failed (exit {res.returncode}): {res.stderr.strip()}"]
			if not obj_path.exists():
				return [f"itanium_lib ({host}) missing itanium_lib.o"]
			obj_bytes[host] = obj_path.read_bytes()
		if obj_bytes["jit"] != obj_bytes["mizu"]:
			return ["itanium_lib H-Det parity failed between jit and mizu"]

		readelf = find_readelf()
		if readelf:
			syms = subprocess.run([readelf, "-W", "--syms", str(root_dir / "itanium_lib.o")], capture_output=True, text=True, timeout=30).stdout
			for expected in ("_ZN4math3addEii", "_ZN4math5scaleEd", "_ZN4math7counterE", "kept_unused", "real_fn", "alias_fn"):
				if expected not in syms:
					return [f"itanium_lib.o missing symbol `{expected}`:\n{syms}"]

		(root_dir / "complex_diag.doir").write_text(exe_source, encoding="utf-8")
		res = run_doir([str(root_dir / "complex_diag.doir")], cwd=root_dir)
		if res.returncode != 0:
			return [f"complex_diag.doir failed (exit {res.returncode}): {res.stderr.strip()}"]
		if can_execute_linux_x64():
			bin_path = root_dir / "program"
			os.chmod(bin_path, 0o755)
			ran = subprocess.run([str(bin_path)], capture_output=True, text=True, timeout=30)
			if ran.returncode != 0:
				return [f"complex_diag execution failed (exit {ran.returncode}): stderr={ran.stderr!r}"]
	return []


def main():
	if not DOIR.exists():
		print(f"property_overrides_run: {DOIR} is missing; build it with `dub build --config=doir --compiler=ldc2`", file=sys.stderr)
		return 1
	checks = [
		("cross-ABI native (SysV <-> preserve_xmm, FP-Call, warm cache, H-Det)", check_cross_abi_native_and_warm_cache),
		("ABI negatives (ABI-Ptr & cross-ABI tail)", check_abi_negatives),
		("pure-DOIR symbol manglers (SYM-Mangle, readelf, C link, H-Det)", check_mangler_overrides),
		("inherited LinkerMetadata, ExceptionPersonality, BlockPasses, user attrs", check_inherited_metadata_and_user_attrs),
		("C11 overrides (DOIR_ABI_SYSV, mangler, visibility, H-Det)", check_c11_overrides),
		("Itanium mangler, alias/used, std.complex Annex G, std.diagnostics", check_itanium_mangler_alias_used_and_complex),
	]
	failed = 0
	for label, fn in checks:
		problems = fn()
		if problems:
			failed += 1
			print(f"FAIL [{label}]:")
			for problem in problems:
				print(f"  {problem}")
		else:
			print(f"ok   [{label}]")
	print(f"property_overrides_run: {len(checks) - failed}/{len(checks)} checks passed")
	return 1 if failed else 0


if __name__ == "__main__":
	sys.exit(main())
