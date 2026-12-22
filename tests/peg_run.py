#!/usr/bin/env python3
"""End-to-end verification of Phase 15.6 Wave D built-in `language "peg"` and `.peg` frontend:
  1. Inline `language "peg"` Pratt calculator with `@action(fn_name)`, `@fixit`, Layer 1 metadata + `AT-Query`,
     Layer 2 typed `nodes.<rule>` (Pratt `left`/`right`/`operand`, child accessors, `text`/`span`),
     Layer 3 `parse_cst` + `reduce`, native ELF64 execution, and `H-Det` (`jit` vs `mizu`) parity.
  2. Inline `{ ... }` action bodies in both plain DOIR and `@action(doirp)` (multi-round `I-Language` composition)
     plus `\x7B`/`\x7D` brace escaping inside inline `language "peg"`.
  3. Standalone `.peg` file with literal `{`/`}` rules imported into a namespace + explicit `bind_frontend`
     registering an embedded custom DSL (`language "mini_kv" { ... }`).
  4. Compile-time validation diagnostics: PEG syntax errors, left recursion, undefined rules, invalid `@pratt`,
     failing `@fixit` self-verification, static grammar lint warnings, and compile-time stale rule read rejection.
"""

import os
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
DOIR = ROOT / "bin" / ("doir.exe" if os.name == "nt" else "doir")


def run_doir(args, cwd, timeout=120, env=None):
	"""Invokes `bin/doir` with `args` inside `cwd`."""
	return subprocess.run([str(DOIR), *args], cwd=cwd, capture_output=True, text=True, timeout=timeout, env=env)


def check_pratt_calc_and_hdet():
	"""Inline `language "peg"` Pratt grammar + typed `nodes.*` + `@action` `reduce` + `parse_cst` + `AT-Query` + `H-Det`."""
	source = """i64 : alias = std.i64
u8 : alias = std.u8
u32 : alias = std.u32
u64 : alias = std.u64

parse_dec : (text: compiler.byte_pointer, len: compiler.pointer_sized) -> i64 = {
	i64_ptr : type = compiler.pointer(i64)
	word_ptr : type = compiler.pointer(compiler.pointer_sized)
	acc_slot : i64_ptr = std.stack.allocate(i64)
	i_slot : word_ptr = std.stack.allocate(compiler.pointer_sized)
	z64 : i64 = 0
	ten : i64 = 10
	z : compiler.pointer_sized = 0
	one : compiler.pointer_sized = 1
	zero_ch : compiler.byte = 48
	_ : i64 = std.pointers.store(acc_slot, z64)
	_ : compiler.pointer_sized = std.pointers.store(i_slot, z)
	cond : block = {
		i : compiler.pointer_sized = std.pointers.load(i_slot)
		ok : compiler.bit = std.integer.is_less(i, len)
		_ : _ = std.block_result(ok)
	}
	body : block = {
		i : compiler.pointer_sized = std.pointers.load(i_slot)
		b : compiler.byte = compiler.builder.string_byte_at(text, i)
		d_byte : compiler.byte = std.integer.subtract(b, zero_ch)
		d_u64 : u64 = std.numbers.widen(d_byte)
		d_i64 : i64 = std.reinterpret_bits(d_u64)
		prev : i64 = std.pointers.load(acc_slot)
		mul10 : i64 = std.integer.multiply(prev, ten)
		next : i64 = std.integer.add(mul10, d_i64)
		_ : i64 = std.pointers.store(acc_slot, next)
		ni : compiler.pointer_sized = std.integer.add(i, one)
		_ : compiler.pointer_sized = std.pointers.store(i_slot, ni)
		_ : _ = std.block_result(std.nothing)
	}
	_ : void = std.while(cond, body)
	res : i64 = std.pointers.load(acc_slot)
	_ : _ = std.return(res)
}

calc : namespace = {
	language "peg" {
		prog <- ws expr ws !.
		@pratt
		expr <- primary
		  -- unary:
		  @action(eval_neg)
		  | prefix neg <- '-'
		  -- multiplicative:
		  @action(eval_mul)
		  | left mul <- '*'
		  -- additive:
		  @action(eval_add)
		  | left add <- '+'
		primary <- '(' ws expr ws ')' / num
		@token
		@action(eval_num)
		num <- [0-9]+
		@skipped
		ws <- [ \\t]*
		@fixit(CALC001) {
			bad:     "$a:num ++ $b:num"
			good:    "$a + $b"
			message: "use single `+` for addition"
			title:   "Replace `++` with `+`"
			sample:  a = "1", b = "2"
		}
	}
}

eval_num : (cst_root: compiler.entity, node: compiler.entity, ctx: i64) -> i64 = {
	txt : compiler.byte_pointer = calc.nodes.num.text(cst_root, node)
	sb : compiler.pointer_sized = calc.nodes.num.start_byte(node)
	eb : compiler.pointer_sized = calc.nodes.num.end_byte(node)
	ln : compiler.pointer_sized = std.integer.subtract(eb, sb)
	v : i64 = parse_dec(txt, ln)
	_ : _ = std.return(v)
}

eval_neg : (cst_root: compiler.entity, node: compiler.entity, ctx: i64) -> i64 = {
	op : compiler.entity = calc.nodes.neg.operand(node)
	z : i64 = 0
	v : i64 = calc.reduce(cst_root, op, ctx, z)
	negated : i64 = std.integer.subtract(z, v)
	_ : _ = std.return(negated)
}

eval_mul : (cst_root: compiler.entity, node: compiler.entity, ctx: i64) -> i64 = {
	l : compiler.entity = calc.nodes.mul.left(node)
	r : compiler.entity = calc.nodes.mul.right(node)
	z : i64 = 0
	lv : i64 = calc.reduce(cst_root, l, ctx, z)
	rv : i64 = calc.reduce(cst_root, r, ctx, z)
	p : i64 = std.integer.multiply(lv, rv)
	_ : _ = std.return(p)
}

eval_add : (cst_root: compiler.entity, node: compiler.entity, ctx: i64) -> i64 = {
	l : compiler.entity = calc.nodes.add.left(node)
	r : compiler.entity = calc.nodes.add.right(node)
	z : i64 = 0
	lv : i64 = calc.reduce(cst_root, l, ctx, z)
	rv : i64 = calc.reduce(cst_root, r, ctx, z)
	s : i64 = std.integer.add(lv, rv)
	_ : _ = std.return(s)
}

run_comptime_checks : () -> i64 = {
	// Layer 1 metadata & AT-Query discovery.
	calc_ent : compiler.entity = compiler.entity_of(calc)
	has_meta : compiler.bit = compiler.attributes.has(calc_ent, calc.grammar_metadata_attr)
	m1 : std.null_terminated_string = "PEG grammar namespace carries ECRS grammar_metadata attribute"
	_ : void = std.diagnostics.assert(has_meta, m1)
	found_cnt : compiler.pointer_sized = compiler.attributes.query_count(compiler.invalid_entity, calc.grammar_metadata_attr)
	z_cnt : compiler.pointer_sized = 0
	has_any : compiler.bit = std.integer.is_greater(found_cnt, z_cnt)
	m2 : std.null_terminated_string = "AT-Query finds PEG grammar namespace"
	_ : void = std.diagnostics.assert(has_any, m2)
	expected_start : compiler.u32 = calc.rules.prog
	same_start : compiler.bit = std.integer.is_equal(calc.start_rule, expected_start)
	m3 : std.null_terminated_string = "start_rule matches rules.prog"
	_ : void = std.diagnostics.assert(same_start, m3)

	// Layer 2 typed CST accessors + Layer 3 parse_cst & reduce.
	expr_text : compiler.byte_pointer = "-2 + 3 * (4 + 10)"
	root : compiler.entity = calc.parse_cst(expr_text)
	is_prog : compiler.bit = calc.nodes.prog.is(root)
	m4 : std.null_terminated_string = "root matches nodes.prog.is"
	_ : void = std.diagnostics.assert(is_prog, m4)
	top_expr : compiler.entity = calc.nodes.prog.expr(root)
	is_expr : compiler.bit = calc.nodes.expr.is(top_expr)
	m5 : std.null_terminated_string = "direct child accessor returns expr node"
	_ : void = std.diagnostics.assert(is_expr, m5)
	sp : calc.nodes.span_t = calc.nodes.prog.span(root)
	end_fld : compiler.entity = compiler.entity_of(calc.nodes.span_t.end_byte)
	end_b : compiler.pointer_sized = compiler.field_of(sp, end_fld)
	exp_len : compiler.pointer_sized = 17
	len_ok : compiler.bit = std.integer.is_equal(end_b, exp_len)
	m6 : std.null_terminated_string = "span end_byte matches input length"
	_ : void = std.diagnostics.assert(len_ok, m6)

	ctx0 : i64 = 0
	val : i64 = calc.reduce(root, root, ctx0, ctx0)
	_ : _ = std.return(val)
}

answer_ct : i64 = run_comptime_checks()
answer_rt : i64 = std.comptime_to_runtime(answer_ct)
expected_ct : i64 = 40
expected_rt : i64 = std.comptime_to_runtime(expected_ct)
ok : compiler.bit = std.integer.is_equal(answer_rt, expected_rt)
ok_blk : block = {
	msg_lit : std.byte_pointer = "peg_calc ok\\n"
	msg_st : std.byte_pointer = std.static.allocate_read_only(msg_lit)
	msg : std.byte_pointer = std.comptime_to_runtime(msg_st)
	len_c : std.pointer_sized = 12
	len_rt : std.pointer_sized = std.comptime_to_runtime(len_c)
	out : std.pointer_difference = std.os.files.standard_output()
	_ : std.pointer_difference = std.os.files.write(out, msg, len_rt)
	z_c : std.u8 = 0
	z : std.u8 = std.comptime_to_runtime(z_c)
	_ : void = std.os.process.exit(z)
}
bad_blk : block = {
	one_c : std.u8 = 1
	one : std.u8 = std.comptime_to_runtime(one_c)
	_ : void = std.os.process.exit(one)
}
_ : void = std.if(ok, ok_blk, bad_blk)
z_end_c : std.u8 = 0
z_end : std.u8 = std.comptime_to_runtime(z_end_c)
_ : void = std.os.process.exit(z_end)
"""
	bins = {}
	for host in ("jit", "mizu"):
		with tempfile.TemporaryDirectory() as td:
			src_path = pathlib.Path(td) / "peg_calc.doir"
			src_path.write_text(source, encoding="utf-8")
			built = run_doir([f"--comptime-host={host}", str(src_path)], cwd=td)
			if built.returncode != 0:
				return [f"peg_calc ({host}): build failed ({built.returncode}):\n{built.stderr}"]
			prog = pathlib.Path(td) / "program"
			if not prog.exists():
				return [f"peg_calc ({host}): missing `program` artifact"]
			bins[host] = prog.read_bytes()
			os.chmod(prog, 0o755)
			ran = subprocess.run([str(prog)], capture_output=True, text=True, timeout=30)
			if ran.returncode != 0 or ran.stdout != "peg_calc ok\n":
				return [f"peg_calc ({host}): exit={ran.returncode} stdout={ran.stdout!r}"]
	if bins["jit"] != bins["mizu"]:
		return [f"peg_calc H-Det mismatch: jit ({len(bins['jit'])}B) != mizu ({len(bins['mizu'])}B)"]
	return []


def check_inline_actions_and_brace_escape():
	"""Inline `{ ... }` action bodies (plain DOIR + `@action(doirp)` multi-round expansion) and `\\x7B`/`\\x7D` brace escape."""
	source = """i64 : alias = std.i64

mini : namespace = {
	language "peg" {
		prog <- ws item ws !.
		item <- brace_box / tagged
		@action(doir)
		brace_box <- '\\x7B' ws 'X' ws '\\x7D' {
			v : i64 = 17
			_ : _ = std.return(v)
		}
		@action(doirp)
		tagged <- 'Y' {
			a : i64 = 20
			b : i64 = 25
			sum := a `std.integer.add` b
			std.return(sum)
		}
		@skipped
		ws <- [ \\t]*
	}
}

eval_both : () -> i64 = {
	s1 : compiler.byte_pointer = "{ X }"
	r1 : compiler.entity = mini.parse_cst(s1)
	s2 : compiler.byte_pointer = "Y"
	r2 : compiler.entity = mini.parse_cst(s2)
	c0 : i64 = 0
	v1 : i64 = mini.reduce(r1, r1, c0, c0)
	v2 : i64 = mini.reduce(r2, r2, c0, c0)
	tot : i64 = std.integer.add(v1, v2)
	_ : _ = std.return(tot)
}

res_ct : i64 = eval_both()
res_rt : i64 = std.comptime_to_runtime(res_ct)
exp_ct : i64 = 62
exp_rt : i64 = std.comptime_to_runtime(exp_ct)
eq : compiler.bit = std.integer.is_equal(res_rt, exp_rt)
ok_b : block = {
	msg_lit : std.byte_pointer = "peg_inline_actions ok\\n"
	msg_st : std.byte_pointer = std.static.allocate_read_only(msg_lit)
	msg : std.byte_pointer = std.comptime_to_runtime(msg_st)
	len_c : std.pointer_sized = 22
	len_rt : std.pointer_sized = std.comptime_to_runtime(len_c)
	out : std.pointer_difference = std.os.files.standard_output()
	_ : std.pointer_difference = std.os.files.write(out, msg, len_rt)
	z_c : std.u8 = 0
	z : std.u8 = std.comptime_to_runtime(z_c)
	_ : void = std.os.process.exit(z)
}
bad_b : block = {
	one_c : std.u8 = 1
	one : std.u8 = std.comptime_to_runtime(one_c)
	_ : void = std.os.process.exit(one)
}
_ : void = std.if(eq, ok_b, bad_b)
z_end_c : std.u8 = 0
z_end : std.u8 = std.comptime_to_runtime(z_end_c)
_ : void = std.os.process.exit(z_end)
"""
	with tempfile.TemporaryDirectory() as td:
		src_path = pathlib.Path(td) / "peg_inline.doir"
		src_path.write_text(source, encoding="utf-8")
		built = run_doir([str(src_path)], cwd=td)
		if built.returncode != 0:
			return [f"peg_inline_actions: build failed ({built.returncode}):\n{built.stderr}"]
		prog = pathlib.Path(td) / "program"
		if not prog.exists():
			return [f"peg_inline_actions: missing `program` artifact:\n{built.stderr}"]
		os.chmod(prog, 0o755)
		ran = subprocess.run([str(prog)], capture_output=True, text=True, timeout=30)
		if ran.returncode != 0 or ran.stdout != "peg_inline_actions ok\n":
			return [f"peg_inline_actions: exit={ran.returncode} stdout={ran.stdout!r}"]
	return []


def check_standalone_peg_file_and_bind_frontend():
	"""Standalone `.peg` file (with unmatched `{` / `}` rules!) + `bind_frontend` powering an embedded `language "mini_kv"` DSL."""
	peg_text = """# Standalone .peg file with unmatched brace token rules (zero brace-enforestation pitfalls)
doc <- ws entry+ !.
entry <- open_brace ws key ws '=' ws val ws close_brace ws
@token
open_brace <- '{'
@token
close_brace <- '}'
key <- [a-z_]+
val <- [0-9]+
@skipped
ws <- [ \\t\\r\\n]*
"""
	# User overlay registering the custom `mini_kv` frontend using the imported standalone `.peg` file + `bind_frontend`.
	overlay_text = """kv_grammar : namespace = {
	p : std.null_terminated_string = "mini_kv.peg"
	_ : _ = std.import(p)
}

lower_kv : (cst_root: compiler.entity, target_block: compiler.entity, insert_before: compiler.entity) -> void = {
	word_ptr : type = compiler.pointer(compiler.pointer_sized)
	cnt : compiler.pointer_sized = kv_grammar.nodes.doc.entry_count(cst_root)
	i_slot : word_ptr = std.stack.allocate(compiler.pointer_sized)
	z : compiler.pointer_sized = 0
	one : compiler.pointer_sized = 1
	i64_ty : compiler.byte_pointer = "std.i64"
	_ : compiler.pointer_sized = std.pointers.store(i_slot, z)
	cond : block = {
		i : compiler.pointer_sized = std.pointers.load(i_slot)
		lt : compiler.bit = std.integer.is_less(i, cnt)
		_ : _ = std.block_result(lt)
	}
	body : block = {
		i : compiler.pointer_sized = std.pointers.load(i_slot)
		ni : compiler.pointer_sized = std.integer.add(i, one)
		_ : compiler.pointer_sized = std.pointers.store(i_slot, ni)
		ent : compiler.entity = kv_grammar.nodes.doc.entry_at(cst_root, i)
		kn : compiler.entity = kv_grammar.nodes.entry.key(ent)
		vn : compiler.entity = kv_grammar.nodes.entry.val(ent)
		ktxt : compiler.byte_pointer = kv_grammar.nodes.key.text(cst_root, kn)
		vtxt : compiler.byte_pointer = kv_grammar.nodes.val.text(cst_root, vn)
		decl : compiler.entity = compiler.builder.create_lookup_literal(target_block, insert_before, ktxt, i64_ty, vtxt)
		sb : compiler.pointer_sized = kv_grammar.nodes.entry.start_byte(ent)
		eb : compiler.pointer_sized = kv_grammar.nodes.entry.end_byte(ent)
		_ : compiler.entity = compiler.builder.set_source_span(decl, cst_root, sb, eb)
		_ : _ = std.block_result(std.nothing)
	}
	_ : void = std.while(cond, body)
	_ : _ = std.return(std.nothing)
}

kv_lang : compiler.byte_pointer = "mini_kv"
_ : _ = kv_grammar.bind_frontend(kv_lang, lower_kv)
"""
	program_text = """i64 : alias = std.i64
language "mini_kv" {
	{ alpha = 19 }
	{ beta = 23 }
}
sum_ct : i64 = std.integer.add(alpha, beta)
sum_rt : i64 = std.comptime_to_runtime(sum_ct)
exp_ct : i64 = 42
exp_rt : i64 = std.comptime_to_runtime(exp_ct)
ok : compiler.bit = std.integer.is_equal(sum_rt, exp_rt)
ok_b : block = {
	msg_lit : std.byte_pointer = "peg_standalone_dsl ok\\n"
	msg_st : std.byte_pointer = std.static.allocate_read_only(msg_lit)
	msg : std.byte_pointer = std.comptime_to_runtime(msg_st)
	len_c : std.pointer_sized = 22
	len_rt : std.pointer_sized = std.comptime_to_runtime(len_c)
	out : std.pointer_difference = std.os.files.standard_output()
	_ : std.pointer_difference = std.os.files.write(out, msg, len_rt)
	z_c : std.u8 = 0
	z : std.u8 = std.comptime_to_runtime(z_c)
	_ : void = std.os.process.exit(z)
}
bad_b : block = {
	one_c : std.u8 = 1
	one : std.u8 = std.comptime_to_runtime(one_c)
	_ : void = std.os.process.exit(one)
}
_ : void = std.if(ok, ok_b, bad_b)
z_end_c : std.u8 = 0
z_end : std.u8 = std.comptime_to_runtime(z_end_c)
_ : void = std.os.process.exit(z_end)
"""
	with tempfile.TemporaryDirectory() as td:
		tdir = pathlib.Path(td)
		(tdir / "mini_kv.peg").write_text(peg_text, encoding="utf-8")
		overlay_path = tdir / "kv_overlay.doir"
		overlay_path.write_text(overlay_text, encoding="utf-8")
		prog_src = tdir / "use_kv.doir"
		prog_src.write_text(program_text, encoding="utf-8")
		env = os.environ.copy()
		env["DOIR_BUILTIN"] = str(overlay_path)
		built = run_doir([str(prog_src)], cwd=td, env=env)
		if built.returncode != 0:
			return [f"peg_standalone_dsl: build failed ({built.returncode}):\n{built.stderr}"]
		prog = tdir / "program"
		os.chmod(prog, 0o755)
		ran = subprocess.run([str(prog)], capture_output=True, text=True, timeout=30)
		if ran.returncode != 0 or ran.stdout != "peg_standalone_dsl ok\n":
			return [f"peg_standalone_dsl: exit={ran.returncode} stdout={ran.stdout!r}"]
	return []


def check_validation_diagnostics_and_lints():
	"""Compile-time errors (left recursion, undefined rule, invalid @pratt, failing @fixit, stale rule access) and static lint warnings."""
	problems = []
	negatives = [
		("left_recursion", "g : namespace = {\n\tlanguage \"peg\" {\n\t\texpr <- expr '+' '1' / '1'\n\t}\n}\n", "left"),
		("undefined_rule", "g : namespace = {\n\tlanguage \"peg\" {\n\t\tstart <- does_not_exist\n\t}\n}\n", "undefined"),
		("invalid_pratt", "g : namespace = {\n\tlanguage \"peg\" {\n\t\t@pratt\n\t\texpr <- [0-9]+\n\t\t@extend(missing_expr, above: add)\n\t\t| left sub <- '-'\n\t}\n}\n", "missing_expr"),
		("bad_fixit", "g : namespace = {\n\tlanguage \"peg\" {\n\t\tstart <- 'ok' !.\n\t\t@fixit(E1) {\n\t\t\tbad: \"ok\"\n\t\t\tgood: \"ok\"\n\t\t\tmessage: \"bad\"\n\t\t\ttitle: \"Fix\"\n\t\t}\n\t}\n}\n", "bad"),
		("stale_rule_read", "g : namespace = {\n\tlanguage \"peg\" {\n\t\tstart <- 'ok'\n\t}\n}\nx : compiler.u32 = g.rules.renamed_away\n", "R-Qual"),
	]
	with tempfile.TemporaryDirectory() as td:
		for name, src, needle in negatives:
			p = pathlib.Path(td) / f"{name}.doir"
			p.write_text(src, encoding="utf-8")
			r = run_doir(["check", str(p)], cwd=td)
			if r.returncode == 0:
				problems.append(f"validation/{name}: expected non-zero exit, got 0")
			elif needle.lower() not in (r.stderr + r.stdout).lower():
				problems.append(f"validation/{name}: expected {needle!r} in diagnostic, got:\n{r.stderr}")

		# Static grammar lint warning: prefix shadowing must emit a Warning while still succeeding!
		warn_p = pathlib.Path(td) / "lint_warn.doir"
		warn_p.write_text("g : namespace = {\n\tlanguage \"peg\" {\n\t\tstart <- 'a' / 'ab'\n\t}\n}\nx : compiler.u32 = g.rules.start\n", encoding="utf-8")
		rw = run_doir(["check", str(warn_p)], cwd=td)
		if rw.returncode != 0:
			problems.append(f"validation/lint_warn: expected exit 0 with warning, got {rw.returncode}:\n{rw.stderr}")
		elif "warning" not in (rw.stderr + rw.stdout).lower():
			problems.append(f"validation/lint_warn: expected warning diagnostic, got:\n{rw.stderr}\n{rw.stdout}")
	return problems


def main():
	if not DOIR.exists():
		print(f"peg_run: {DOIR} is missing", file=sys.stderr)
		return 1
	checks = [
		("Pratt calculator + typed nodes + @action + parse_cst + AT-Query + H-Det", check_pratt_calc_and_hdet),
		("Inline DOIR & @action(doirp) actions + \\x7B/\\x7D brace escape", check_inline_actions_and_brace_escape),
		("Standalone .peg file + bind_frontend embedded DSL", check_standalone_peg_file_and_bind_frontend),
		("Compile-time PEG validation diagnostics & static lint warnings", check_validation_diagnostics_and_lints),
	]
	failed = 0
	for label, fn in checks:
		errs = fn()
		if errs:
			failed += 1
			for err in errs:
				print(f"peg_run [{label}]: {err}", file=sys.stderr)
	print(f"peg_run: {len(checks) - failed}/{len(checks)} Wave D PEG frontend checks passed")
	return 1 if failed else 0


if __name__ == "__main__":
	sys.exit(main())
