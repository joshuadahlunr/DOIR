#!/usr/bin/env python3
"""End-to-end verification of Phase 15.6 Wave E pure-DOIR middle-end (`std/analysis.doir` + `std/aegraph.doir`):
  1. `std/analysis.doir` memoized `Q-Library` CFG, exact dominators, and SSA liveness queries
     (including `ExtraSuccessor` edges and unreachable blocks) across both `jit` and `mizu` comptime hosts.
  2. `std/analysis.doir` `alias_query` (`must_alias`, `no_alias`, `may_alias`) via `std.copy`,
     distinct `std.stack.allocate`, `PointerProvenance`, `NoAlias`, `AliasScope`, and `TbaaType` chains.
  3. `std/aegraph.doir` Cranelift-style acyclic e-graph saturation + cost-based extraction + O(1) def-use DCE:
     constant folding (incl. width-sensitive `==`/`!=`), algebraic identities, constant reassociation,
     strength reduction (`* 8`, `/ 4`, `% 8`), commutative GVN/CSE (`(a+b)` vs `(b+a)`), CFG/atomic barrier
     preservation, `--verify-passes`, native ELF64 execution, and bit-identical `H-Det` (`jit` vs `mizu`) parity.
"""

import os
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
DOIR = ROOT / "bin" / ("doir.exe" if os.name == "nt" else "doir")


def run_doir(args, cwd, timeout=120):
	"""Invokes `bin/doir` with `args` inside `cwd`."""
	return subprocess.run([str(DOIR), *args], cwd=cwd, capture_output=True, text=True, timeout=timeout)


def check_analysis_cfg_dom_liveness():
	"""Verifies `std/analysis.doir` CFG, exact dominators, and liveness queries on diamond + loop + unreachable CFG."""
	analysis_path = (ROOT / "std" / "analysis.doir").as_posix()
	source = f'''ana_path : std.null_terminated_string = "{analysis_path}"
_ : _ = std.import(ana_path)

// Layout of `diamond_blk`:
//   BB0: c1, r1, v0, jump_to_if(cond, l_then)  -> succs: BB1, BB2
//   BB1: v_else, jump_to(l_join)               -> succs: BB3
//   BB2: l_then, v_then                        -> succs: BB3 (fallthrough)
//   BB3: l_join, v_use, jump_to_if(cond, l_join) -> succs: BB3, BB4
//   BB4: return(v_use)                         -> succs: (none)
//   BB5: l_dead, v_dead, block_result(v_dead)  -> unreachable!
diamond_fn : (cond: std.u1, x: std.u64) -> std.u64 = {{
	diamond_blk : block = {{
		c1 : std.u64 = 1
		r1 : std.u64 = std.comptime_to_runtime(c1)
		v0 : std.u64 = std.integer.add(x, r1)
		_ : void = std.jump_to_if(cond, l_then)
		v_else : std.u64 = std.integer.add(v0, r1)
		_ : void = std.jump_to(l_join)
		l_then : std.label = std.place_label()
		v_then : std.u64 = std.integer.subtract(v0, r1)
		l_join : std.label = std.place_label()
		v_use : std.u64 = std.integer.add(v0, r1)
		_ : void = std.jump_to_if(cond, l_join)
		_ : _ = std.return(v_use)
		l_dead : std.label = std.place_label()
		v_dead : std.u64 = std.integer.add(x, r1)
		_ : _ = std.block_result(v_dead)
	}}
	out : std.u64 = std.run_block(diamond_blk)
	_ : _ = std.return(out)
}}

// ExtraSuccessor test block (before attaching `ExtraSuccessor`, BB1 is unreachable):
extra_edge_fn : (x: std.u64) -> std.u64 = {{
	extra_blk : block = {{
		c2 : std.u64 = 2
		r2 : std.u64 = std.comptime_to_runtime(c2)
		v_a : std.u64 = std.integer.add(x, r2)
		_ : _ = std.return(v_a)
		l_extra : std.label = std.place_label()
		v_b : std.u64 = std.integer.add(v_a, r2)
		_ : _ = std.block_result(v_b)
	}}
	out : std.u64 = std.run_block(extra_blk)
	_ : _ = std.return(out)
}}

verify_all_t : type = () -> compiler.pointer_sized
_ : type = compiler.always_comptime(verify_all_t)
_ : type = std.functions.never_inline(verify_all_t)
verify_all : verify_all_t = {{
	msg : std.null_terminated_string = "analysis check failed"
	z : compiler.pointer_sized = 0
	b1 : compiler.pointer_sized = 1
	b2 : compiler.pointer_sized = 2
	b3 : compiler.pointer_sized = 3
	b4 : compiler.pointer_sized = 4
	b5 : compiler.pointer_sized = 5
	b6 : compiler.pointer_sized = 6
	s8 : compiler.pointer_sized = 8
	s9 : compiler.pointer_sized = 9

	fn_body : compiler.entity = compiler.entity_of(diamond_fn)
	blk : compiler.entity = compiler.builder.statement_at(fn_body, z)

	// 1. CFG block count = 6 (BB0..BB5), plus repeated call to verify `Q-Library` memoization.
	bc : compiler.pointer_sized = analysis.cfg_block_count(blk)
	bc_memo : compiler.pointer_sized = analysis.cfg_block_count(blk)
	ok_bc : std.u1 = std.integer.is_equal(bc, b6)
	ok_bc_m : std.u1 = std.integer.is_equal(bc_memo, b6)
	m_bc : std.null_terminated_string = "cfg_block_count != 6"
	_ : void = std.diagnostics.assert(ok_bc, m_bc)
	_ : void = std.diagnostics.assert(ok_bc_m, m_bc)

	// Statement-to-block mapping: stmt 2 (`v0`) in BB0, stmt 4 (`v_else`) in BB1, stmt 6 (`l_then`) in BB2, stmt 8 (`l_join`) in BB3.
	bb_v0 : compiler.pointer_sized = analysis.cfg_block_of_statement(blk, b2)
	bb_ve : compiler.pointer_sized = analysis.cfg_block_of_statement(blk, b4)
	bb_lt : compiler.pointer_sized = analysis.cfg_block_of_statement(blk, b6)
	bb_lj : compiler.pointer_sized = analysis.cfg_block_of_statement(blk, s8)
	ok_m0 : std.u1 = std.integer.is_equal(bb_v0, z)
	ok_m1 : std.u1 = std.integer.is_equal(bb_ve, b1)
	ok_m2 : std.u1 = std.integer.is_equal(bb_lt, b2)
	ok_m3 : std.u1 = std.integer.is_equal(bb_lj, b3)
	m_map : std.null_terminated_string = "cfg_block_of_statement mismatch"
	_ : void = std.diagnostics.assert(ok_m0, m_map)
	_ : void = std.diagnostics.assert(ok_m1, m_map)
	_ : void = std.diagnostics.assert(ok_m2, m_map)
	_ : void = std.diagnostics.assert(ok_m3, m_map)

	// Block start/end bounds for BB0 = [0, 4).
	st0 : compiler.pointer_sized = analysis.cfg_block_start(blk, z)
	en0 : compiler.pointer_sized = analysis.cfg_block_end(blk, z)
	ok_st0 : std.u1 = std.integer.is_equal(st0, z)
	ok_en0 : std.u1 = std.integer.is_equal(en0, b4)
	m_bnd : std.null_terminated_string = "cfg_block_start/end mismatch"
	_ : void = std.diagnostics.assert(ok_st0, m_bnd)
	_ : void = std.diagnostics.assert(ok_en0, m_bnd)

	// Successors & predecessors:
	// BB0 -> BB1, BB2; BB1 -> BB3; BB2 -> BB3; BB3 -> BB3 (loop), BB4; BB4 -> none.
	s0c : compiler.pointer_sized = analysis.cfg_succ_count(blk, z)
	s1c : compiler.pointer_sized = analysis.cfg_succ_count(blk, b1)
	s2c : compiler.pointer_sized = analysis.cfg_succ_count(blk, b2)
	s3c : compiler.pointer_sized = analysis.cfg_succ_count(blk, b3)
	s4c : compiler.pointer_sized = analysis.cfg_succ_count(blk, b4)
	ok_s0c : std.u1 = std.integer.is_equal(s0c, b2)
	ok_s1c : std.u1 = std.integer.is_equal(s1c, b1)
	ok_s2c : std.u1 = std.integer.is_equal(s2c, b1)
	ok_s3c : std.u1 = std.integer.is_equal(s3c, b2)
	ok_s4c : std.u1 = std.integer.is_equal(s4c, z)
	m_succ : std.null_terminated_string = "cfg_succ_count mismatch"
	_ : void = std.diagnostics.assert(ok_s0c, m_succ)
	_ : void = std.diagnostics.assert(ok_s1c, m_succ)
	_ : void = std.diagnostics.assert(ok_s2c, m_succ)
	_ : void = std.diagnostics.assert(ok_s3c, m_succ)
	_ : void = std.diagnostics.assert(ok_s4c, m_succ)

	// BB3 has 3 predecessors: BB1, BB2, and BB3 itself (loop backedge).
	p3c : compiler.pointer_sized = analysis.cfg_pred_count(blk, b3)
	ok_p3c : std.u1 = std.integer.is_equal(p3c, b3)
	m_pred : std.null_terminated_string = "cfg_pred mismatch"
	_ : void = std.diagnostics.assert(ok_p3c, m_pred)
	p3_0 : compiler.pointer_sized = analysis.cfg_pred_at(blk, b3, z)
	p3_1 : compiler.pointer_sized = analysis.cfg_pred_at(blk, b3, b1)
	p3_2 : compiler.pointer_sized = analysis.cfg_pred_at(blk, b3, b2)
	ok_p30 : std.u1 = std.integer.is_equal(p3_0, b1)
	ok_p31 : std.u1 = std.integer.is_equal(p3_1, b2)
	ok_p32 : std.u1 = std.integer.is_equal(p3_2, b3)
	_ : void = std.diagnostics.assert(ok_p30, m_pred)
	_ : void = std.diagnostics.assert(ok_p31, m_pred)
	_ : void = std.diagnostics.assert(ok_p32, m_pred)

	// Reachability: BB0..BB4 reachable, BB5 (`l_dead`) unreachable!
	r0 : std.u1 = analysis.cfg_is_reachable(blk, z)
	r3 : std.u1 = analysis.cfg_is_reachable(blk, b3)
	r4 : std.u1 = analysis.cfg_is_reachable(blk, b4)
	r5 : std.u1 = analysis.cfg_is_reachable(blk, b5)
	not_r5 : std.u1 = std.logical_not(r5)
	m_rch : std.null_terminated_string = "cfg_is_reachable mismatch"
	_ : void = std.diagnostics.assert(r0, m_rch)
	_ : void = std.diagnostics.assert(r3, m_rch)
	_ : void = std.diagnostics.assert(r4, m_rch)
	_ : void = std.diagnostics.assert(not_r5, m_rch)

	// 2. Exact dominators:
	//   idom(BB0) = 0 (entry); idom(BB1) = BB0; idom(BB2) = BB0; idom(BB3) = BB0; idom(BB4) = BB3; idom(BB5) = invalid_block.
	id0 : compiler.pointer_sized = analysis.dom_immediate(blk, z)
	id1 : compiler.pointer_sized = analysis.dom_immediate(blk, b1)
	id2 : compiler.pointer_sized = analysis.dom_immediate(blk, b2)
	id3 : compiler.pointer_sized = analysis.dom_immediate(blk, b3)
	id4 : compiler.pointer_sized = analysis.dom_immediate(blk, b4)
	id5 : compiler.pointer_sized = analysis.dom_immediate(blk, b5)
	ok_id0 : std.u1 = std.integer.is_equal(id0, z)
	ok_id1 : std.u1 = std.integer.is_equal(id1, z)
	ok_id2 : std.u1 = std.integer.is_equal(id2, z)
	ok_id3 : std.u1 = std.integer.is_equal(id3, z)
	ok_id4 : std.u1 = std.integer.is_equal(id4, b3)
	ok_id5 : std.u1 = std.integer.is_equal(id5, analysis.invalid_block)
	m_dom : std.null_terminated_string = "dom_immediate mismatch"
	_ : void = std.diagnostics.assert(ok_id0, m_dom)
	_ : void = std.diagnostics.assert(ok_id1, m_dom)
	_ : void = std.diagnostics.assert(ok_id2, m_dom)
	_ : void = std.diagnostics.assert(ok_id3, m_dom)
	_ : void = std.diagnostics.assert(ok_id4, m_dom)
	_ : void = std.diagnostics.assert(ok_id5, m_dom)

	d03 : std.u1 = analysis.dom_dominates(blk, z, b3)
	d13 : std.u1 = analysis.dom_dominates(blk, b1, b3)
	d23 : std.u1 = analysis.dom_dominates(blk, b2, b3)
	d34 : std.u1 = analysis.dom_dominates(blk, b3, b4)
	not_d13 : std.u1 = std.logical_not(d13)
	not_d23 : std.u1 = std.logical_not(d23)
	m_dd : std.null_terminated_string = "dom_dominates mismatch"
	_ : void = std.diagnostics.assert(d03, m_dd)
	_ : void = std.diagnostics.assert(not_d13, m_dd)
	_ : void = std.diagnostics.assert(not_d23, m_dd)
	_ : void = std.diagnostics.assert(d34, m_dd)

	// Statement-level dominance: stmt 2 (`v0`) dominates stmt 9 (`v_use`), stmt 4 (`v_else`) does NOT dominate stmt 9.
	sd_yes : std.u1 = analysis.dom_statement_dominates(blk, b2, s9)
	sd_no : std.u1 = analysis.dom_statement_dominates(blk, b4, s9)
	not_sd_no : std.u1 = std.logical_not(sd_no)
	m_sd : std.null_terminated_string = "dom_statement_dominates mismatch"
	_ : void = std.diagnostics.assert(sd_yes, m_sd)
	_ : void = std.diagnostics.assert(not_sd_no, m_sd)

	// 3. Liveness:
	//   `v0` (stmt 2): live-out BB0, live-in BB1/BB2/BB3, live-out BB3 (backedge!), NOT live-in BB0 or BB4!
	//   `v_use` (stmt 9): live-out BB3, live-in BB4!
	v0_ent : compiler.entity = compiler.builder.statement_at(blk, b2)
	vuse_ent : compiler.entity = compiler.builder.statement_at(blk, s9)

	v0_in0 : std.u1 = analysis.liveness_is_live_in(blk, z, v0_ent)
	v0_out0 : std.u1 = analysis.liveness_is_live_out(blk, z, v0_ent)
	v0_in1 : std.u1 = analysis.liveness_is_live_in(blk, b1, v0_ent)
	v0_in2 : std.u1 = analysis.liveness_is_live_in(blk, b2, v0_ent)
	v0_in3 : std.u1 = analysis.liveness_is_live_in(blk, b3, v0_ent)
	v0_out3 : std.u1 = analysis.liveness_is_live_out(blk, b3, v0_ent)
	v0_in4 : std.u1 = analysis.liveness_is_live_in(blk, b4, v0_ent)
	not_v0_in0 : std.u1 = std.logical_not(v0_in0)
	not_v0_in4 : std.u1 = std.logical_not(v0_in4)
	m_lv : std.null_terminated_string = "liveness v0 mismatch"
	_ : void = std.diagnostics.assert(not_v0_in0, m_lv)
	_ : void = std.diagnostics.assert(v0_out0, m_lv)
	_ : void = std.diagnostics.assert(v0_in1, m_lv)
	_ : void = std.diagnostics.assert(v0_in2, m_lv)
	_ : void = std.diagnostics.assert(v0_in3, m_lv)
	_ : void = std.diagnostics.assert(v0_out3, m_lv)
	_ : void = std.diagnostics.assert(not_v0_in4, m_lv)

	vu_out3 : std.u1 = analysis.liveness_is_live_out(blk, b3, vuse_ent)
	vu_in4 : std.u1 = analysis.liveness_is_live_in(blk, b4, vuse_ent)
	m_lvu : std.null_terminated_string = "liveness v_use mismatch"
	_ : void = std.diagnostics.assert(vu_out3, m_lvu)
	_ : void = std.diagnostics.assert(vu_in4, m_lvu)

	// Live-in count of BB4 is exactly 1 (`v_use`), live-out count of BB4 is 0.
	li4 : compiler.pointer_sized = analysis.liveness_live_in_count(blk, b4)
	lo4 : compiler.pointer_sized = analysis.liveness_live_out_count(blk, b4)
	ok_li4 : std.u1 = std.integer.is_equal(li4, b1)
	ok_lo4 : std.u1 = std.integer.is_equal(lo4, z)
	m_lvc : std.null_terminated_string = "liveness count mismatch"
	_ : void = std.diagnostics.assert(ok_li4, m_lvc)
	_ : void = std.diagnostics.assert(ok_lo4, m_lvc)

	// 4. Before attaching `ExtraSuccessor`, BB1 (`l_extra`) in `extra_blk` is unreachable.
	efn : compiler.entity = compiler.entity_of(extra_edge_fn)
	eblk : compiler.entity = compiler.builder.statement_at(efn, z)
	e_bc : compiler.pointer_sized = analysis.cfg_block_count(eblk)
	ok_ebc : std.u1 = std.integer.is_equal(e_bc, b2)
	m_ex : std.null_terminated_string = "extra_blk pre-edge mismatch"
	_ : void = std.diagnostics.assert(ok_ebc, m_ex)
	r_before : std.u1 = analysis.cfg_is_reachable(eblk, b1)
	not_rb : std.u1 = std.logical_not(r_before)
	_ : void = std.diagnostics.assert(not_rb, m_ex)

	_ : _ = std.return(bc)
}}

checked : compiler.pointer_sized = verify_all()
c6 : compiler.pointer_sized = 6
ok_all : std.u1 = std.integer.is_equal(checked, c6)
done_msg : std.null_terminated_string = "verify_all count mismatch"
_ : void = std.diagnostics.assert(ok_all, done_msg)
'''
	with tempfile.TemporaryDirectory(prefix="doir_wave_e_ana_") as tmp:
		src_path = pathlib.Path(tmp) / "analysis_cfg_test.doir"
		src_path.write_text(source, encoding="utf-8")
		for host in ("jit", "mizu"):
			res = run_doir(["check", f"--comptime-host={host}", str(src_path)], cwd=tmp)
			assert res.returncode == 0, f"analysis CFG/dom/liveness failed on {host}:\n{res.stdout}\n{res.stderr}"

	# Also verify `ExtraSuccessor` (`CFG-Edge`) edge recognition inside a bound pass that attaches `ExtraSuccessor` first!
	extra_source = f'''ana_path : std.null_terminated_string = "{analysis_path}"
_ : _ = std.import(ana_path)

check_extra_pass_t : type = (root: std.meta.entity) -> void
_ : type = compiler.always_comptime(check_extra_pass_t)
_ : type = std.functions.never_inline(check_extra_pass_t)
check_extra_pass : check_extra_pass_t = {{
	msg : std.null_terminated_string = "extra successor check failed"
	z : compiler.pointer_sized = 0
	b1 : compiler.pointer_sized = 1
	s3 : compiler.pointer_sized = 3
	s4 : compiler.pointer_sized = 4
	ret_stmt : compiler.entity = compiler.builder.statement_at(root, s3)
	lbl_stmt : compiler.entity = compiler.builder.statement_at(root, s4)
	_ : compiler.entity = compiler.builder.add_extra_successor(ret_stmt, lbl_stmt)
	// Query `analysis` after attaching `ExtraSuccessor`: BB0 now reaches BB1 (`l_extra`) and dominates BB1!
	s0c : compiler.pointer_sized = analysis.cfg_succ_count(root, z)
	s0_0 : compiler.pointer_sized = analysis.cfg_succ_at(root, z, z)
	r1 : std.u1 = analysis.cfg_is_reachable(root, b1)
	id1 : compiler.pointer_sized = analysis.dom_immediate(root, b1)
	ok_s0c : std.u1 = std.integer.is_equal(s0c, b1)
	ok_s00 : std.u1 = std.integer.is_equal(s0_0, b1)
	ok_id1 : std.u1 = std.integer.is_equal(id1, z)
	_ : void = std.diagnostics.assert(ok_s0c, msg)
	_ : void = std.diagnostics.assert(ok_s00, msg)
	_ : void = std.diagnostics.assert(r1, msg)
	_ : void = std.diagnostics.assert(ok_id1, msg)
	_ : _ = std.return(std.nothing)
}}
extra_pass_name : compiler.byte_pointer = "test.check_extra_edge"
_ : check_extra_pass_t = compiler.levels.bind_pass(check_extra_pass, extra_pass_name)

run_blk : block = {{
	c2 : std.u64 = 2
	r2 : std.u64 = std.comptime_to_runtime(c2)
	v_a : std.u64 = std.integer.add(r2, r2)
	_ : void = std.jump_to(l_end)
	l_extra : std.label = std.place_label()
	v_b : std.u64 = std.integer.add(v_a, r2)
	l_end : std.label = std.place_label()
	_ : _ = std.block_result(v_a)
}}
attr_bp : compiler.attributes.core.block_passes = compiler.attributes.core.block_passes(extra_pass_name)
run_blk_ent : compiler.entity = compiler.entity_of(run_blk)
_ : compiler.attributes.core.block_passes = compiler.attributes.set(run_blk_ent, compiler.attributes.core.id_block_passes, attr_bp)
val : std.u64 = std.run_block(run_blk)
c0 : std.u8 = 0
code0 : std.u8 = std.comptime_to_runtime(c0)
_ : void = std.os.process.exit(code0)
'''
	with tempfile.TemporaryDirectory(prefix="doir_wave_e_extra_") as tmp:
		src_path = pathlib.Path(tmp) / "extra_edge_test.doir"
		src_path.write_text(extra_source, encoding="utf-8")
		res = run_doir([str(src_path)], cwd=tmp)
		assert res.returncode == 0, f"ExtraSuccessor analysis test failed:\n{res.stdout}\n{res.stderr}"
	print("  [PASS] check_analysis_cfg_dom_liveness (CFG, exact doms, liveness, ExtraSuccessor, Q-Library memo, jit+mizu)")


def check_analysis_alias():
	"""Verifies `std/analysis.doir` `alias_query` across `std.copy`, stack allocs, `PointerProvenance`, `NoAlias`, `AliasScope`, and `TbaaType`."""
	analysis_path = (ROOT / "std" / "analysis.doir").as_posix()
	source = f'''ana_path : std.null_terminated_string = "{analysis_path}"
_ : _ = std.import(ana_path)

u64_ptr : type = std.types.pointer(std.u64)

alias_pass_t : type = (root: std.meta.entity) -> void
_ : type = compiler.always_comptime(alias_pass_t)
_ : type = std.functions.never_inline(alias_pass_t)
alias_pass : alias_pass_t = {{
	msg : std.null_terminated_string = "alias_query assertion failed"
	s0 : compiler.pointer_sized = 0
	s1 : compiler.pointer_sized = 1
	s2 : compiler.pointer_sized = 2
	s3 : compiler.pointer_sized = 3
	s4 : compiler.pointer_sized = 4
	s5 : compiler.pointer_sized = 5
	s6 : compiler.pointer_sized = 6
	s7 : compiler.pointer_sized = 7
	s8 : compiler.pointer_sized = 8
	s9 : compiler.pointer_sized = 9
	s10 : compiler.pointer_sized = 10

	e_sa : compiler.entity = compiler.builder.statement_at(root, s0)
	e_sb : compiler.entity = compiler.builder.statement_at(root, s1)
	e_cp : compiler.entity = compiler.builder.statement_at(root, s2)
	e_p0 : compiler.entity = compiler.builder.statement_at(root, s3)
	e_p1 : compiler.entity = compiler.builder.statement_at(root, s4)
	e_na : compiler.entity = compiler.builder.statement_at(root, s5)
	e_sc0 : compiler.entity = compiler.builder.statement_at(root, s6)
	e_sc1 : compiler.entity = compiler.builder.statement_at(root, s7)
	e_raw : compiler.entity = compiler.builder.statement_at(root, s8)
	e_tb_i : compiler.entity = compiler.builder.statement_at(root, s9)
	e_tb_f : compiler.entity = compiler.builder.statement_at(root, s10)

	// Attach canonical AT-Core alias attributes (IDs 29, 30, 31, 32).
	prov0 : compiler.attributes.core.pointer_provenance = compiler.attributes.core.pointer_provenance(e_sa, compiler.attributes.pointer_provenance_kind.stack)
	prov1 : compiler.attributes.core.pointer_provenance = compiler.attributes.core.pointer_provenance(e_sb, compiler.attributes.pointer_provenance_kind.stack)
	_ : compiler.attributes.core.pointer_provenance = compiler.attributes.set(e_p0, compiler.attributes.core.id_pointer_provenance, prov0)
	_ : compiler.attributes.core.pointer_provenance = compiler.attributes.set(e_p1, compiler.attributes.core.id_pointer_provenance, prov1)

	na_v : compiler.attributes.core.noalias = compiler.attributes.core.noalias(compiler.invalid_entity)
	_ : compiler.attributes.core.noalias = compiler.attributes.set(e_na, compiler.attributes.core.id_noalias, na_v)

	id10 : std.u64 = 10
	id20 : std.u64 = 20
	asc0 : compiler.attributes.core.alias_scope = compiler.attributes.core.alias_scope(root, id10)
	asc1 : compiler.attributes.core.alias_scope = compiler.attributes.core.alias_scope(root, id20)
	_ : compiler.attributes.core.alias_scope = compiler.attributes.set(e_sc0, compiler.attributes.core.id_alias_scope, asc0)
	_ : compiler.attributes.core.alias_scope = compiler.attributes.set(e_sc1, compiler.attributes.core.id_alias_scope, asc1)

	// Pure TBAA hierarchy: `e_raw` = root, `e_tb_i` = int (parent=`e_raw`), `e_tb_f` = float (parent=`e_raw`).
	z : compiler.pointer_sized = 0
	z8 : compiler.byte = 0
	t_root_tag : compiler.byte_pointer = "root"
	t_int_tag : compiler.byte_pointer = "int"
	t_flt_tag : compiler.byte_pointer = "float"
	t_root : compiler.attributes.core.tbaa_type = compiler.attributes.core.tbaa_type(compiler.invalid_entity, t_root_tag, z, z8)
	t_int : compiler.attributes.core.tbaa_type = compiler.attributes.core.tbaa_type(e_raw, t_int_tag, z, z8)
	t_flt : compiler.attributes.core.tbaa_type = compiler.attributes.core.tbaa_type(e_raw, t_flt_tag, z, z8)
	_ : compiler.attributes.core.tbaa_type = compiler.attributes.set(e_raw, compiler.attributes.core.id_tbaa_type, t_root)
	_ : compiler.attributes.core.tbaa_type = compiler.attributes.set(e_tb_i, compiler.attributes.core.id_tbaa_type, t_int)
	_ : compiler.attributes.core.tbaa_type = compiler.attributes.set(e_tb_f, compiler.attributes.core.id_tbaa_type, t_flt)

	// 1. Same entity & `std.copy` -> must_alias (2)
	q_same : std.u8 = analysis.alias_query(e_sa, e_sa)
	q_copy : std.u8 = analysis.alias_query(e_sa, e_cp)
	ok_same : std.u1 = std.integer.is_equal(q_same, analysis.alias_kind.must_alias)
	ok_copy : std.u1 = std.integer.is_equal(q_copy, analysis.alias_kind.must_alias)
	_ : void = std.diagnostics.assert(ok_same, msg)
	_ : void = std.diagnostics.assert(ok_copy, msg)

	// 2. Distinct stack allocations -> no_alias (0)
	q_stk : std.u8 = analysis.alias_query(e_sa, e_sb)
	ok_stk : std.u1 = std.integer.is_equal(q_stk, analysis.alias_kind.no_alias)
	_ : void = std.diagnostics.assert(ok_stk, msg)

	// 3. Distinct `PointerProvenance` origins resolving to distinct stack allocations -> no_alias (0)
	q_prov : std.u8 = analysis.alias_query(e_p0, e_p1)
	ok_prov : std.u1 = std.integer.is_equal(q_prov, analysis.alias_kind.no_alias)
	_ : void = std.diagnostics.assert(ok_prov, msg)

	// 4. `NoAlias` attribute -> no_alias (0) against any distinct entity
	q_na : std.u8 = analysis.alias_query(e_na, e_raw)
	ok_na : std.u1 = std.integer.is_equal(q_na, analysis.alias_kind.no_alias)
	_ : void = std.diagnostics.assert(ok_na, msg)

	// 5. Same-domain distinct `AliasScope` -> no_alias (0)
	q_sc : std.u8 = analysis.alias_query(e_sc0, e_sc1)
	ok_sc : std.u1 = std.integer.is_equal(q_sc, analysis.alias_kind.no_alias)
	_ : void = std.diagnostics.assert(ok_sc, msg)

	// 6. Pure TBAA incomparable branches (`int` vs `float`) -> no_alias (0), parent-child (`root` vs `int`) -> may_alias (1)
	q_tb_disj : std.u8 = analysis.alias_query(e_tb_i, e_tb_f)
	q_tb_compat : std.u8 = analysis.alias_query(e_raw, e_tb_i)
	ok_tbd : std.u1 = std.integer.is_equal(q_tb_disj, analysis.alias_kind.no_alias)
	ok_tbc : std.u1 = std.integer.is_equal(q_tb_compat, analysis.alias_kind.may_alias)
	_ : void = std.diagnostics.assert(ok_tbd, msg)
	_ : void = std.diagnostics.assert(ok_tbc, msg)

	// 7. Unconstrained distinct pointers (`e_p0` vs `e_raw`) -> may_alias (1)
	q_may : std.u8 = analysis.alias_query(e_p0, e_raw)
	ok_may : std.u1 = std.integer.is_equal(q_may, analysis.alias_kind.may_alias)
	_ : void = std.diagnostics.assert(ok_may, msg)

	_ : _ = std.return(std.nothing)
}}
alias_pass_name : compiler.byte_pointer = "test.check_alias"
_ : alias_pass_t = compiler.levels.bind_pass(alias_pass, alias_pass_name)

alias_blk : block = {{
	s_a : u64_ptr = std.stack.allocate(std.u64)
	s_b : u64_ptr = std.stack.allocate(std.u64)
	s_cp : u64_ptr = std.copy(s_a)
	p0 : std.byte_pointer = std.reinterpret_bits(s_a)
	p1 : std.byte_pointer = std.reinterpret_bits(s_b)
	p_na : std.byte_pointer = std.reinterpret_bits(s_a)
	p_sc0 : std.byte_pointer = std.reinterpret_bits(s_a)
	p_sc1 : std.byte_pointer = std.reinterpret_bits(s_b)
	p_raw : std.byte_pointer = std.reinterpret_bits(s_a)
	p_tbi : std.byte_pointer = std.reinterpret_bits(s_a)
	p_tbf : std.byte_pointer = std.reinterpret_bits(s_b)
	_ : _ = std.block_result(p_raw)
}}
attr_bp : compiler.attributes.core.block_passes = compiler.attributes.core.block_passes(alias_pass_name)
alias_blk_ent : compiler.entity = compiler.entity_of(alias_blk)
_ : compiler.attributes.core.block_passes = compiler.attributes.set(alias_blk_ent, compiler.attributes.core.id_block_passes, attr_bp)
_ : std.byte_pointer = std.run_block(alias_blk)
c0 : std.u8 = 0
code0 : std.u8 = std.comptime_to_runtime(c0)
_ : void = std.os.process.exit(code0)
'''
	with tempfile.TemporaryDirectory(prefix="doir_wave_e_alias_") as tmp:
		src_path = pathlib.Path(tmp) / "alias_test.doir"
		src_path.write_text(source, encoding="utf-8")
		for host in ("jit", "mizu"):
			res = run_doir([f"--comptime-host={host}", str(src_path)], cwd=tmp)
			assert res.returncode == 0, f"alias_query test failed on {host}:\n{res.stdout}\n{res.stderr}"
	print("  [PASS] check_analysis_alias (must/no/may alias, stack, provenance, NoAlias, AliasScope, TBAA, jit+mizu)")


def check_aegraph_opt_verify_and_hdet():
	"""Verifies `std/aegraph.doir` saturation, rewrites, strength reduction, GVN/CSE, `--verify-passes`, execution, and `H-Det`."""
	aegraph_path = (ROOT / "std" / "aegraph.doir").as_posix()
	source = f'''eg_path : std.null_terminated_string = "{aegraph_path}"
_ : _ = std.import(eg_path)

// Post-optimization IR verifier pass: runs immediately after `std.aegraph.optimize` on `hot_blk`
// and asserts that mul/div/rem were strength-reduced to shl/shr/and and duplicate `a*8`/`a<<3` CSE'd to 1 `shl`!
verify_ir_t : type = (root: std.meta.entity) -> void
_ : type = compiler.always_comptime(verify_ir_t)
_ : type = std.functions.never_inline(verify_ir_t)
verify_ir : verify_ir_t = {{
	msg : std.null_terminated_string = "aegraph IR verification failed"
	z : compiler.pointer_sized = 0
	one : compiler.pointer_sized = 1
	noop_b : block = {{ _ : _ = std.block_result(std.nothing) ; }}
	info : compiler.attributes.core.block = compiler.attributes.get(root, compiler.attributes.core.id_block)
	cf : compiler.entity = compiler.entity_of(compiler.attributes.core.block.count)
	cnt : compiler.pointer_sized = compiler.field_of(info, cf)

	mul_fn : compiler.entity = compiler.entity_of(std.integer.multiply)
	div_fn : compiler.entity = compiler.entity_of(std.integer.divide)
	rem_fn : compiler.entity = compiler.entity_of(std.integer.remainder)
	shl_fn : compiler.entity = compiler.entity_of(std.integer.shift_left)
	shr_fn : compiler.entity = compiler.entity_of(std.integer.shift_right)
	and_fn : compiler.entity = compiler.entity_of(std.integer.bitwise_and)

	ps_ptr : type = std.types.pointer(compiler.pointer_sized)
	mul_c : ps_ptr = std.stack.allocate(compiler.pointer_sized)
	div_c : ps_ptr = std.stack.allocate(compiler.pointer_sized)
	rem_c : ps_ptr = std.stack.allocate(compiler.pointer_sized)
	shl_c : ps_ptr = std.stack.allocate(compiler.pointer_sized)
	shr_c : ps_ptr = std.stack.allocate(compiler.pointer_sized)
	and_c : ps_ptr = std.stack.allocate(compiler.pointer_sized)
	i_s : ps_ptr = std.stack.allocate(compiler.pointer_sized)
	_ : compiler.pointer_sized = std.pointers.store(mul_c, z)
	_ : compiler.pointer_sized = std.pointers.store(div_c, z)
	_ : compiler.pointer_sized = std.pointers.store(rem_c, z)
	_ : compiler.pointer_sized = std.pointers.store(shl_c, z)
	_ : compiler.pointer_sized = std.pointers.store(shr_c, z)
	_ : compiler.pointer_sized = std.pointers.store(and_c, z)
	_ : compiler.pointer_sized = std.pointers.store(i_s, z)

	more : block = {{
		i : compiler.pointer_sized = std.pointers.load(i_s)
		ok : std.u1 = std.integer.is_less(i, cnt)
		_ : _ = std.block_result(ok)
	}}
	step : block = {{
		i : compiler.pointer_sized = std.pointers.load(i_s)
		st : compiler.entity = compiler.builder.statement_at(root, i)
		has_c : std.u1 = compiler.attributes.has(st, compiler.attributes.core.id_call_information)
		chk : block = {{
			ci : compiler.attributes.core.call_information = compiler.attributes.get(st, compiler.attributes.core.id_call_information)
			tf : compiler.entity = compiler.entity_of(compiler.attributes.core.call_information.callee)
			cal : compiler.entity = compiler.field_of(ci, tf)
			is_mul : std.u1 = compiler.handle_equal(cal, mul_fn)
			is_div : std.u1 = compiler.handle_equal(cal, div_fn)
			is_rem : std.u1 = compiler.handle_equal(cal, rem_fn)
			is_shl : std.u1 = compiler.handle_equal(cal, shl_fn)
			is_shr : std.u1 = compiler.handle_equal(cal, shr_fn)
			is_and : std.u1 = compiler.handle_equal(cal, and_fn)
			b_mul : block = {{ v : compiler.pointer_sized = std.pointers.load(mul_c); nv : compiler.pointer_sized = std.integer.add(v, one); _ : compiler.pointer_sized = std.pointers.store(mul_c, nv); _ : _ = std.block_result(std.nothing); }}
			b_div : block = {{ v : compiler.pointer_sized = std.pointers.load(div_c); nv : compiler.pointer_sized = std.integer.add(v, one); _ : compiler.pointer_sized = std.pointers.store(div_c, nv); _ : _ = std.block_result(std.nothing); }}
			b_rem : block = {{ v : compiler.pointer_sized = std.pointers.load(rem_c); nv : compiler.pointer_sized = std.integer.add(v, one); _ : compiler.pointer_sized = std.pointers.store(rem_c, nv); _ : _ = std.block_result(std.nothing); }}
			b_shl : block = {{ v : compiler.pointer_sized = std.pointers.load(shl_c); nv : compiler.pointer_sized = std.integer.add(v, one); _ : compiler.pointer_sized = std.pointers.store(shl_c, nv); _ : _ = std.block_result(std.nothing); }}
			b_shr : block = {{ v : compiler.pointer_sized = std.pointers.load(shr_c); nv : compiler.pointer_sized = std.integer.add(v, one); _ : compiler.pointer_sized = std.pointers.store(shr_c, nv); _ : _ = std.block_result(std.nothing); }}
			b_and : block = {{ v : compiler.pointer_sized = std.pointers.load(and_c); nv : compiler.pointer_sized = std.integer.add(v, one); _ : compiler.pointer_sized = std.pointers.store(and_c, nv); _ : _ = std.block_result(std.nothing); }}
			_ : void = std.if(is_mul, b_mul, noop_b)
			_ : void = std.if(is_div, b_div, noop_b)
			_ : void = std.if(is_rem, b_rem, noop_b)
			_ : void = std.if(is_shl, b_shl, noop_b)
			_ : void = std.if(is_shr, b_shr, noop_b)
			_ : void = std.if(is_and, b_and, noop_b)
			_ : _ = std.block_result(std.nothing)
		}}
		_ : void = std.if(has_c, chk, noop_b)
		ni : compiler.pointer_sized = std.integer.add(i, one)
		_ : compiler.pointer_sized = std.pointers.store(i_s, ni)
		_ : _ = std.block_result(std.nothing)
	}}
	_ : void = std.while(more, step)

	nmul : compiler.pointer_sized = std.pointers.load(mul_c)
	ndiv : compiler.pointer_sized = std.pointers.load(div_c)
	nrem : compiler.pointer_sized = std.pointers.load(rem_c)
	nshl : compiler.pointer_sized = std.pointers.load(shl_c)
	nshr : compiler.pointer_sized = std.pointers.load(shr_c)
	nand : compiler.pointer_sized = std.pointers.load(and_c)

	ok_mul : std.u1 = std.integer.is_equal(nmul, z)
	ok_div : std.u1 = std.integer.is_equal(ndiv, z)
	ok_rem : std.u1 = std.integer.is_equal(nrem, z)
	ok_shl : std.u1 = std.integer.is_equal(nshl, one)
	ok_shr : std.u1 = std.integer.is_equal(nshr, one)
	ok_and : std.u1 = std.integer.is_equal(nand, one)
	_ : void = std.diagnostics.assert(ok_mul, msg)
	_ : void = std.diagnostics.assert(ok_div, msg)
	_ : void = std.diagnostics.assert(ok_rem, msg)
	_ : void = std.diagnostics.assert(ok_shl, msg)
	_ : void = std.diagnostics.assert(ok_shr, msg)
	_ : void = std.diagnostics.assert(ok_and, msg)
	_ : _ = std.return(std.nothing)
}}
verify_name : compiler.byte_pointer = "test.verify_aegraph_ir"
_ : verify_ir_t = compiler.levels.bind_pass(verify_ir, verify_name)
combined_sched : compiler.byte_pointer = "sequential(std.aegraph.optimize, test.verify_aegraph_ir)"

compute_aegraph : (a: std.u64, b: std.u64) -> std.u64 = {{
	hot_blk : block = {{
		c0 : std.u64 = 0
		c1 : std.u64 = 1
		c2 : std.u64 = 2
		c3 : std.u64 = 3
		c4 : std.u64 = 4
		c5 : std.u64 = 5
		c7 : std.u64 = 7
		c8 : std.u64 = 8
		c10 : std.u64 = 10
		c32 : std.u64 = 32
		r0 : std.u64 = std.comptime_to_runtime(c0)
		r1 : std.u64 = std.comptime_to_runtime(c1)
		r2 : std.u64 = std.comptime_to_runtime(c2)
		r3 : std.u64 = std.comptime_to_runtime(c3)
		r4 : std.u64 = std.comptime_to_runtime(c4)
		r5 : std.u64 = std.comptime_to_runtime(c5)
		r7 : std.u64 = std.comptime_to_runtime(c7)
		r8 : std.u64 = std.comptime_to_runtime(c8)
		r10 : std.u64 = std.comptime_to_runtime(c10)
		r32 : std.u64 = std.comptime_to_runtime(c32)

		// 1. Chained constant folding: `(10 + 32) * 2 = 84`, plus width-sensitive `==` (`2 == 4 -> 0`, `7 == 7 -> 1`).
		cf0 : std.u64 = std.integer.add(r10, r32)
		cf1 : std.u64 = std.integer.multiply(cf0, r2)
		eq_f : std.u1 = std.integer.is_equal(r2, r4)
		eq_t : std.u1 = std.integer.is_equal(r7, r7)
		eq_f64 : std.u64 = std.numbers.widen(eq_f)
		eq_t64 : std.u64 = std.numbers.widen(eq_t)

		// 2. Algebraic identities: `a + 0`, `a - 0`, `a - a`, `a * 1`, `a * 0`, `a ^ a`, `a & a`, `a | 0`, `a == a`, `copy(a)`.
		id_add0 : std.u64 = std.integer.add(a, r0)
		id_sub0 : std.u64 = std.integer.subtract(id_add0, r0)
		id_subx : std.u64 = std.integer.subtract(a, a)
		id_mul1 : std.u64 = std.integer.multiply(id_sub0, r1)
		id_mul0 : std.u64 = std.integer.multiply(b, r0)
		id_xorx : std.u64 = std.bitwise_xor(b, b)
		id_andx : std.u64 = std.bitwise_and(id_mul1, a)
		id_or0 : std.u64 = std.bitwise_or(id_andx, r0)
		id_cp : std.u64 = std.copy(id_or0)
		id_eqx : std.u1 = std.integer.is_equal(a, a)
		id_eqx64 : std.u64 = std.numbers.widen(id_eqx)

		// 3. Chained constant reassociation: `((id_cp + 3) + 5) + 7 -> a + 15`.
		ra0 : std.u64 = std.integer.add(id_cp, r3)
		ra1 : std.u64 = std.integer.add(ra0, r5)
		ra2 : std.u64 = std.integer.add(ra1, r7)

		// 4. Strength reduction + CSE: `a * 8` (`a << 3`), `a << 3` (CSE'd with `a * 8`!), `b / 4` (`b >> 2`), `b % 8` (`b & 7`).
		sr_m : std.u64 = std.integer.multiply(a, r8)
		sr_m_dup : std.u64 = std.shift_left(a, r3)
		sr_d : std.u64 = std.integer.divide(b, r4)
		sr_r : std.u64 = std.integer.remainder(b, r8)

		// 5. Commutative GVN/CSE: `(a + b)` and `(b + a)` deduplicate!
		gvn1 : std.u64 = std.integer.add(a, b)
		gvn2 : std.u64 = std.integer.add(b, a)

		// 6. Dead pure computations eliminated by O(1) def-use DCE.
		dead0 : std.u64 = std.integer.add(a, r32)
		dead1 : std.u64 = std.integer.multiply(dead0, r7)

		// 7. Atomic side effect preserved (`EffectEdge`).
		u64_ptr : type = std.types.pointer(std.u64)
		cell : u64_ptr = std.stack.allocate(std.u64)
		_ : std.u64 = std.pointers.store(cell, r4)
		at_v : std.u64 = std.atomics.load(cell, compiler.atomic_orderings.sequentially_consistent)

		// For a = 10, b = 27: 84 + 0 + 1 + 0 + 0 + 0 + 1 + 25 + 80 + 80 + 6 + 3 + 37 + 37 + 4 = 358
		t0 : std.u64 = std.integer.add(cf1, eq_f64)
		t1 : std.u64 = std.integer.add(t0, eq_t64)
		t2 : std.u64 = std.integer.add(t1, id_subx)
		t3 : std.u64 = std.integer.add(t2, id_mul0)
		t4 : std.u64 = std.integer.add(t3, id_xorx)
		t5 : std.u64 = std.integer.add(t4, id_eqx64)
		t6 : std.u64 = std.integer.add(t5, ra2)
		t7 : std.u64 = std.integer.add(t6, sr_m)
		t8 : std.u64 = std.integer.add(t7, sr_m_dup)
		t9 : std.u64 = std.integer.add(t8, sr_d)
		t10 : std.u64 = std.integer.add(t9, sr_r)
		t11 : std.u64 = std.integer.add(t10, gvn1)
		t12 : std.u64 = std.integer.add(t11, gvn2)
		total : std.u64 = std.integer.add(t12, at_v)
		_ : _ = std.block_result(total)
	}}
	_ : block = aegraph.attach(hot_blk, combined_sched)
	out : std.u64 = std.run_block(hot_blk)
	_ : _ = std.return(out)
}}

ca : std.u64 = 10
cb : std.u64 = 27
ra : std.u64 = std.comptime_to_runtime(ca)
rb : std.u64 = std.comptime_to_runtime(cb)
got : std.u64 = compute_aegraph(ra, rb)
cexp : std.u64 = 358
rexp : std.u64 = std.comptime_to_runtime(cexp)
ok : std.u1 = std.integer.is_equal(got, rexp)

ok_lit : std.byte_pointer = "aegraph ok\\n"
ok_static : std.byte_pointer = std.static.allocate_read_only(ok_lit)
bad_lit : std.byte_pointer = "aegraph FAIL\\n"
bad_static : std.byte_pointer = std.static.allocate_read_only(bad_lit)
ok_len_c : std.pointer_sized = 11
bad_len_c : std.pointer_sized = 13
stdout : std.pointer_difference = std.os.files.standard_output()
pass_b : block = {{
	msg : std.byte_pointer = std.comptime_to_runtime(ok_static)
	ln : std.pointer_sized = std.comptime_to_runtime(ok_len_c)
	_ : std.pointer_difference = std.os.files.write(stdout, msg, ln)
	c0 : std.u8 = 0
	code0 : std.u8 = std.comptime_to_runtime(c0)
	_ : _ = std.block_result(code0)
}}
fail_b : block = {{
	msg : std.byte_pointer = std.comptime_to_runtime(bad_static)
	ln : std.pointer_sized = std.comptime_to_runtime(bad_len_c)
	_ : std.pointer_difference = std.os.files.write(stdout, msg, ln)
	c1 : std.u8 = 1
	code1 : std.u8 = std.comptime_to_runtime(c1)
	_ : _ = std.block_result(code1)
}}
ec : std.u8 = std.if(ok, pass_b, fail_b)
_ : void = std.os.process.exit(ec)
'''
	with tempfile.TemporaryDirectory(prefix="doir_wave_e_eg_") as tmp:
		src_path = pathlib.Path(tmp) / "aegraph_test.doir"
		src_path.write_text(source, encoding="utf-8")
		bins = {}
		for host in ("jit", "mizu"):
			sub = pathlib.Path(tmp) / host
			sub.mkdir()
			r = run_doir(["--verify-passes", f"--comptime-host={host}", str(src_path)], cwd=sub)
			assert r.returncode == 0, f"aegraph {host} build failed:\n{r.stdout}\n{r.stderr}"
			prog = sub / "program"
			assert prog.exists(), f"missing program artifact for {host}"
			bins[host] = prog.read_bytes()

		# H-Det bit-for-bit identical ELF64 across jit and mizu comptime hosts!
		b_jit = bins["jit"]
		b_mizu = bins["mizu"]
		assert b_jit == b_mizu, f"H-Det mismatch: jit={len(b_jit)} bytes vs mizu={len(b_mizu)} bytes"

		# Native ELF64 execution!
		prog_jit = pathlib.Path(tmp) / "jit" / "program"
		os.chmod(prog_jit, 0o755)
		run_res = subprocess.run([str(prog_jit)], cwd=tmp, capture_output=True, text=True, timeout=30)
		assert run_res.returncode == 0, f"aegraph binary failed rc={run_res.returncode}: {run_res.stdout} {run_res.stderr}"
		assert run_res.stdout == "aegraph ok\n", f"unexpected stdout: {run_res.stdout!r}"

		# Also verify level-edge `aegraph.pipelines.standard` via a build script with `--verify-passes`!
		custom_backends = os.path.relpath(ROOT / "tests" / "native" / "backends.linux_elf_custom_sched.doir", tmp)
		build_src = f'''// backends: {custom_backends}
eg_path : std.byte_pointer = "{aegraph_path}"
_ : std.pointer_sized = std.import(eg_path)
sched : compiler.byte_pointer = aegraph.pipelines.standard
_ : compiler.level = compiler.levels.lower_to(std.level, targets.linux, sched)
app_src : compiler.byte_pointer = "aegraph_app.doir"
app_out : compiler.byte_pointer = "built_aegraph_app"
_ : compiler.pointer_sized = compiler.build.executable(app_src, targets.linux, app_out)
'''
		app_src = '''compute : (x: std.u64) -> std.u64 = {
	c8 : std.u64 = 8
	r8 : std.u64 = std.comptime_to_runtime(c8)
	p : std.u64 = std.integer.multiply(x, r8)
	c0 : std.u64 = 0
	r0 : std.u64 = std.comptime_to_runtime(c0)
	q : std.u64 = std.integer.add(p, r0)
	_ : _ = std.return(q)
}
c5 : std.u64 = 5
r5 : std.u64 = std.comptime_to_runtime(c5)
v : std.u64 = compute(r5)
c40 : std.u64 = 40
r40 : std.u64 = std.comptime_to_runtime(c40)
ok : std.u1 = std.integer.is_equal(v, r40)
c0 : std.u8 = 0
c1 : std.u8 = 1
b0 : block = { r : std.u8 = std.comptime_to_runtime(c0); _ : _ = std.block_result(r); }
b1 : block = { r : std.u8 = std.comptime_to_runtime(c1); _ : _ = std.block_result(r); }
ec : std.u8 = std.if(ok, b0, b1)
_ : void = std.os.process.exit(ec)
'''
		(pathlib.Path(tmp) / "aegraph_app.doir").write_text(app_src, encoding="utf-8")
		bs_path = pathlib.Path(tmp) / "aegraph_build.doir"
		bs_path.write_text(build_src, encoding="utf-8")
		r_bs = run_doir(["--verify-passes", str(bs_path)], cwd=tmp)
		assert r_bs.returncode == 0, f"level-edge aegraph.pipelines.standard build failed:\n{r_bs.stdout}\n{r_bs.stderr}"
		app_bin = pathlib.Path(tmp) / "built_aegraph_app"
		os.chmod(app_bin, 0o755)
		r_app = subprocess.run([str(app_bin)], cwd=tmp, capture_output=True, text=True, timeout=30)
		assert r_app.returncode == 0, f"level-edge built app failed rc={r_app.returncode}"
	print(f"  [PASS] check_aegraph_opt_verify_and_hdet ({len(b_jit)} bytes identical jit/mizu, --verify-passes, level-edge pipeline)")


def check_analysis_escapes_frame():
	"""Verifies `std/analysis.doir` `escapes_frame` query on local-only, direct return, indirect slot return, store to out-param, and opaque call escape."""
	analysis_path = (ROOT / "std" / "analysis.doir").as_posix()
	source = f'''ana_path : std.null_terminated_string = "{analysis_path}"
_ : _ = std.import(ana_path)

u64_ptr : type = std.types.pointer(std.u64)
u64_ptr_ptr : type = std.types.pointer(u64_ptr)

sink_fn : (p: u64_ptr) -> void = {{
	_ : _ = std.return(std.nothing)
}}

esc_pass_t : type = (root: std.meta.entity) -> void
_ : type = compiler.always_comptime(esc_pass_t)
_ : type = std.functions.never_inline(esc_pass_t)
esc_pass : esc_pass_t = {{
	msg : std.null_terminated_string = "escapes_frame assertion failed"
	s0 : compiler.pointer_sized = 0
	s1 : compiler.pointer_sized = 1
	s2 : compiler.pointer_sized = 2
	s3 : compiler.pointer_sized = 3
	s4 : compiler.pointer_sized = 4
	e_local : compiler.entity = compiler.builder.statement_at(root, s0)
	e_ret : compiler.entity = compiler.builder.statement_at(root, s1)
	e_call : compiler.entity = compiler.builder.statement_at(root, s2)
	e_indir : compiler.entity = compiler.builder.statement_at(root, s3)
	e_holder : compiler.entity = compiler.builder.statement_at(root, s4)

	// e_local never escapes (`0`), e_ret returns directly (`1`), e_call passes to sink_fn (`1`),
	// e_indir is stored into local slot e_holder and then loaded and returned (`1`), e_holder itself stays local (`0`).
	q_local : std.u1 = analysis.escapes_frame(root, e_local)
	q_ret : std.u1 = analysis.escapes_frame(root, e_ret)
	q_call : std.u1 = analysis.escapes_frame(root, e_call)
	q_indir : std.u1 = analysis.escapes_frame(root, e_indir)
	q_holder : std.u1 = analysis.escapes_frame(root, e_holder)
	not_local : std.u1 = std.logical_not(q_local)
	not_holder : std.u1 = std.logical_not(q_holder)
	_ : void = std.diagnostics.assert(not_local, msg)
	_ : void = std.diagnostics.assert(q_ret, msg)
	_ : void = std.diagnostics.assert(q_call, msg)
	_ : void = std.diagnostics.assert(q_indir, msg)
	_ : void = std.diagnostics.assert(not_holder, msg)
	_ : _ = std.return(std.nothing)
}}
esc_pass_name : compiler.byte_pointer = "test.esc_pass"
_ : esc_pass_t = compiler.levels.bind_pass(esc_pass, esc_pass_name)

target_fn : (cond: std.u1) -> u64_ptr = {{
	a_local : u64_ptr = std.stack.allocate(std.u64)
	a_ret : u64_ptr = std.stack.allocate(std.u64)
	a_call : u64_ptr = std.stack.allocate(std.u64)
	a_indir : u64_ptr = std.stack.allocate(std.u64)
	a_holder : u64_ptr_ptr = std.stack.allocate(u64_ptr)
	c7 : std.u64 = 7
	r7 : std.u64 = std.comptime_to_runtime(c7)
	_ : std.u64 = std.pointers.store(a_local, r7)
	_ : std.u64 = std.pointers.load(a_local)
	_ : void = sink_fn(a_call)
	_ : u64_ptr = std.pointers.store(a_holder, a_indir)
	loaded_p : u64_ptr = std.pointers.load(a_holder)
	b_then : block = {{ _ : _ = std.return(a_ret) ; }}
	b_else : block = {{ _ : _ = std.return(loaded_p) ; }}
	_ : void = std.if(cond, b_then, b_else)
	_ : _ = std.return(loaded_p)
}}
sched : compiler.byte_pointer = "sequential(test.esc_pass)"
bp : compiler.attributes.core.block_passes = compiler.attributes.core.block_passes(sched)
fn_ent : compiler.entity = compiler.entity_of(target_fn)
_ : compiler.attributes.core.block_passes = compiler.attributes.set(fn_ent, compiler.attributes.core.id_block_passes, bp)

c1 : std.u1 = 1
r1 : std.u1 = std.comptime_to_runtime(c1)
_ : u64_ptr = target_fn(r1)
c0 : std.u8 = 0
z0 : std.u8 = std.comptime_to_runtime(c0)
_ : void = std.os.process.exit(z0)
'''
	with tempfile.TemporaryDirectory(prefix="doir-esc-") as tmp:
		src_path = pathlib.Path(tmp) / "test_esc.doir"
		src_path.write_text(source, encoding="utf-8")
		for host in ("jit", "mizu"):
			res = run_doir([f"--comptime-host={host}", str(src_path)], cwd=tmp)
			assert res.returncode == 0, f"escapes_frame test failed on {host}:\n{res.stdout}\n{res.stderr}"
	print("  [PASS] check_analysis_escapes_frame (local/return/call/indirect-slot, jit+mizu)")


def check_vmove_must_consume_negative():
	"""Verifies `V-Move` rejects copying a `std.types.move_only` value and rejects stack-slot use-after-move across a branch."""
	copy_bad = '''Token : type = { id : std.u64 }
_ : type = std.types.move_only(Token)
bad_copy : (t: Token) -> Token = {
	dup : Token = std.copy(t)
	_ : _ = std.return(dup)
}
c1 : std.u64 = 1
r1 : std.u64 = std.comptime_to_runtime(c1)
tok : Token = Token(r1)
_ : Token = bad_copy(tok)
c0 : std.u8 = 0
z0 : std.u8 = std.comptime_to_runtime(c0)
_ : void = std.os.process.exit(z0)
'''
	slot_bad = '''Token : type = { id : std.u64 }
_ : type = std.types.move_only(Token)
Token_ptr : type = std.types.pointer(Token)
bad_slot : (cond: std.u1) -> Token = {
	c1 : std.u64 = 1
	r1 : std.u64 = std.comptime_to_runtime(c1)
	slot : Token_ptr = std.stack.allocate(Token)
	t0 : Token = Token(r1)
	_ : Token = std.pointers.store(slot, t0)
	then_b : block = {
		lv : Token = std.pointers.load(slot)
		_ : Token = std.move(lv)
		_ : _ = std.block_result(std.nothing)
	}
	else_b : block = { _ : _ = std.block_result(std.nothing) ; }
	_ : void = std.if(cond, then_b, else_b)
	// Reachable from `then_b` where `slot` was moved without re-storing!
	after : Token = std.pointers.load(slot)
	_ : _ = std.return(after)
}
t_c : std.u1 = 1
t_r : std.u1 = std.comptime_to_runtime(t_c)
_ : Token = bad_slot(t_r)
c0 : std.u8 = 0
z0 : std.u8 = std.comptime_to_runtime(c0)
_ : void = std.os.process.exit(z0)
'''
	with tempfile.TemporaryDirectory(prefix="doir-vmove-") as tmp:
		p1 = pathlib.Path(tmp) / "copy_bad.doir"
		p1.write_text(copy_bad, encoding="utf-8")
		r1 = run_doir([str(p1)], cwd=tmp)
		assert r1.returncode != 0 and "V-Move" in (r1.stdout + r1.stderr), f"expected V-Move copy rejection:\n{r1.stdout}\n{r1.stderr}"
		p2 = pathlib.Path(tmp) / "slot_bad.doir"
		p2.write_text(slot_bad, encoding="utf-8")
		r2 = run_doir([str(p2)], cwd=tmp)
		assert r2.returncode != 0 and "V-Move" in (r2.stdout + r2.stderr), f"expected V-Move stack-slot rejection:\n{r2.stdout}\n{r2.stderr}"
	print("  [PASS] check_vmove_must_consume_negative (move_only copy + branch stack-slot use-after-move)")


def main():
	print("Running Phase 15.6 Wave E middle-end tests...")
	check_analysis_cfg_dom_liveness()
	check_analysis_alias()
	check_analysis_escapes_frame()
	check_vmove_must_consume_negative()
	check_aegraph_opt_verify_and_hdet()
	print("All 5 Wave E middle-end checks passed.")


if __name__ == "__main__":
	main()
