# AGENTS.md

This file provides architectural rules and guidance for building the query-based DOIR compiler.
Read `STYLE.md` before writing or reviewing code; for profiling, see `docs/profiling.md`.

## Core Mission & References

This project is a clean-sheet, query-driven DOIR compiler.
It replaces the legacy linear waterfall pipeline with an incremental, query-evaluated compiler architecture.

It is two libraries, which the spec's profiles separate (`P-Core`, `P-Full`):
- **DOIRcore** (`core/`, dub package `doir-core`, modules `doir.core.*`) is the embeddable one: the builders, a one-shot parser, the semantics run once in lexical order, a native JIT for the machine it runs on, and `std` built in as native code (`T-Intrinsic`, `L-Embed`).
  Its own rules are in `core/AGENTS.md`.
- **DOIR** (everything else here) is the full compiler built on it: the query engine, incremental commits, the language server, the tower of levels, DOIR-source backends, several targets, and output to files.

Three reference codebases guide implementation (`rustc-architecture.md` summarizes rustc and where DOIR departs from it):
1. **Query-Based Architecture:** [rustc (`rust-lang/rust`, `compiler/`)](https://github.com/rust-lang/rust)
   - Consult for the query engine (`rustc_middle/src/query`), cycle reporting, the red/green dep graph, entity creation inside queries (`create_def`/`TyCtxtFeed`), the comptime interpreter (`rustc_const_eval`, `Machine` trait), and mono-item collection and codegen units.
2. **Syntax & Semantic API:** [Roslyn (`dotnet/roslyn`)](https://github.com/dotnet/roslyn)
   - Consult for IDE-facing semantic models and the idea behind green/red reuse.
     DOIR has no separate syntax tree: the parser builds entities directly, and reuse across edits is reparse matching that keeps entity ids, with Salsa-style revisions on entities deciding what re-runs (`roadmap.md` Phases 1–2).
     Roslyn is lazy and snapshot-based, not dependency-tracked; do not take the query engine from it.
3. **Legacy Implementation:** [DOIR Waterfall Branch (`doir-lang/DOIR/tree/D`)](https://github.com/doir-lang/DOIR/tree/D)
   - Consult for raw semantics, instruction tables (`tools/mizu_gen.d`), and register allocator interval sweeps (`opt/assign_temporaries.d`).
     The parser is written from scratch; consult `source/doir/parser.d` only for which builder calls each declaration form makes and for the edge cases its tests pin down.
     We want to maintain the monolithic libECRS based store, whose design rationale is Dahl & Harris, Onward! '25 ([doi:10.1145/3759429.3762622](https://doi.org/10.1145/3759429.3762622)): plain-data components, entity ids in place of pointers, one parent per node, and tags for node kinds.

## Commands

| Check | Command |
| --- | --- |
| Build compiler | `dub build --config=doir --compiler=ldc2` |
| Unittests | `dub test --compiler=ldc2` |
| Documentation examples | `python3 tests/doctest.py` |
| Layering, naming, style | `python3 tools/lint.py` |
| Generated tables | `uv run tools/gen_tables.py --check` |
| DOIR documentation | `uv run tools/doir_doc.py --check` |
| Conformance corpus | `uv run tests/conformance.py` |
| Full-profile conformance | `uv run tests/conformance.py --checker "bin/doir --corpus --build" --profile full` (build `bin/doir` first) |
| Parser differential | `uv run tests/parse_diff.py` (build `bin/doir` first) |
| Software float model | `uv run tests/software_float.py` |
| Language server | `uv run tests/lsp_test.py` (build `bin/doir` first) |
| Mizu instruction table | `dub build --config=gen-mizu --compiler=ldc2 && bin/gen-mizu --check architectures/architecture.mizu.instructions.doir` (write it without `--check` after Mizu changes) |
| Mizu programs | `uv run tests/mizu_run.py` (build `bin/doir` first; runs on MizuRunner, `$MIZU_RUNNER` or `mizu` on `PATH`, else skipped) |
| Native x86-64 programs | `uv run tests/native_run.py` (build `bin/doir` first) |
| Portable C11 programs | `uv run tests/c_run.py` (build `bin/doir` first) |
| DOIR+ preprocessor | `uv run tests/doirp_run.py` (build `bin/doir` first) |
| Multi-target & bridges | `python3 tests/multitarget_run.py` (build `bin/doir` first) |
| Standard library & `std.os` | `python3 tests/std_run.py` (build `bin/doir` first) |
| Full JIT C99 embedding (`libdoir`) | `python3 tests/embed_full_test.py` |
| 3-JIT release benchmark | `python3 tests/bench_three_jits.py` |
| Comptime `H-Det` differential | `uv run tests/hdet_diff.py` (build `bin/doir` and `core/bin/doir-core` first) |
| Editing simulation | `dub build --config=simulate --build=unittest --compiler=ldc2 && bin/doir-simulate [--seed S] [--seeds K] [--steps N] [--trace] [file.doir...]` |
| Coverage | `python3 tools/coverage.py` |

Entrypoint is `source/main.d`: `doir [-D"declaration"]... [--module-root <dir>] file.doir...` checks and builds each file (`doir.build`, where build scripts drive executables, `.so`, `.o`, and `.bin.doir` via `compiler.build.*`), `doir check` does so writing nothing, `doir --humanize [--interface-only] [-o out.doir] file.bin.doir` converts a `.bin.doir` module back into formatted `.doir` source (`doir.modules` / `doir.printer`), `doir --debug-print [-D"declaration"]... [--module-root <dir>] file.doir...` evaluates and prints the IR with ECRS debugging annotations (`doir.printer.printDebug`), and `doir lsp [--module-root <dir>]` serves the language server; the test tools use the hidden modes `--corpus [--build]`, `--syntax`, `--print` and `--bench`.
Keep the command line minimal: build configuration belongs in DOIR source (including `compiler.build.module` `strict_portable`/`bundle_deps` options), and outside flags stay limited to `-D` declarations (appended to the builtin block via `doir.core.paste.appendText`), `--module-root`, `--comptime-host` / `--comptime-timeout`, and inspection modes (`--humanize`, `--debug-print`); never add ad-hoc user-facing options.
`source/doir/build.d` is a build (`roadmap.md` Phases 6, 7 and 11): the baked-in Level-0 `reference/compiler.doir`, the editable default environment `builtin.doir` (registering `targets.x86_linux` as default host, `targets.mizu`, and `targets.c11` with lazy pre-paste pruning of inactive targets, plus optional user overlay via `$DOIR_BUILTIN` / `$XDG_CONFIG_HOME/doir/builtin.doir` / `~/.config/doir/builtin.doir`), `std/standard.doir`, and the file the build is for, read from the checkout above `bin/`, evaluated by DOIRcore under the full profile, one `doir.semantics.Evaluate` query per declaration, with the bodyless `compiler` builtins folded through its `builtinHook`.
`source/doir/module_cache.d` manages the opt-in `--module-root` mirrored `.bin.doir` cache (including `_std/standard.bin.doir` and `_external/<hash>-<stem>.bin.doir`) with header-only staleness checks and early cutoff on exported `interfaceHash`; `source/doir/modules.d` compiles unified library `.bin.doir` bundles (`--strict-portable`, `--bundle-deps`) and dispatches `--humanize`.
`source/doir/semantics.d` runs the core inside the query engine: its read log becomes `Reads`, its writes `Outputs`, and `freezeLevel`/`unfreeze` are `freeze_level` (`L-Freeze`).
`source/doir/tower.d` reads the build's tower from source before evaluation (`L-Scan`), `source/doir/multitarget.d` resolves per-target liveness (`T-Live`), target bridges (`T-Bridge`), and `O-Bundle` isolation, `doir.core.emission` folds the output builtins, and `source/doir/capi.d` + `include/doir.h` expose **Full JIT** (`libdoir.{a,so}` via `tools/build_capi.py`) extending `libdoir_core`'s `doir_context_t*` with incremental edits/re-JIT, custom P-Full towers, and `compiler.jit_backend(level)` overrides.
`source/doir/lowering.d` lowers the program's `Runtime` lines for the host target once the build evaluates (`L-Entry`, `L-Lower`): it runs the passes the host's edge onto builtin names, inlining each callee's body (the backend's, for a std primitive), folding comptime lines through the core and splicing blocks, emitting functions that survive inlining through `compiler_impl`, registers naive until Phase 9; `doir.build.LowerProgram` runs it as a query that retires the program's declarations (`L-Erase`), and the host's `compiler_impl.write_object` then writes the binary.
`source/doir/comptime.d` delegates comptime execution to `doir.core.comptime` (Phase 10), running non-foldable comptime functions on native `x64` JIT by default on x86-64 with Mizu as portable fallback and differential twin (`--comptime-host=jit|mizu`, `--comptime-timeout`, `H-Det`).
DOIR's debug and unittest builds are optimized, since Mizu's dispatch needs tail calls; an unoptimized one overflows the native stack on a long comptime loop.
`source/doir/lsp/semantics.d` builds an open document for hover's types, modifiers at the hovered line and values; `source/doir/lsp/features/references.d` is references and rename.
`architectures/architecture.mizu.doir` + `abis/abi.mizu.doir` form the Mizu backend `reference/backends.doir` and the default backend paste, beside `format.mizu.doir`, which writes Mizu's portable binary; `architectures/architecture.mizu.instructions.doir` is generated by `tools/gen_mizu.d` from `DOIR/mizu`'s lookup table, so never hand-edit it, and the runner that loads its binaries must be built from the same Mizu.
`--corpus --build` builds a `backends…` case, or a file that lowers a level onto builtin, as the build's backends file.
`reference/compiler.doir` is built into `bin/doir` through dub's `stringImportPaths`, so edit it there and rebuild.
`core/source/doir/core/syntax/tables.d` is generated from `doir.peg` via `tools/gen_tables.py`; never hand-edit it.

## Architectural Mandates

0. **The Core Is a Waterfall (`roadmap.md` Principle 10):**
   - DOIRcore evaluates in lexical order, once, with no query engine, revisions or dependency edges; a forward reference evaluates its declaration on demand, and a stack of declarations being evaluated reports cycles (`Q-Cycle`).
   - Every core entry point works on one declaration and takes an optional read log of the entities it read, null when the core runs alone; DOIR's queries call it and record the log as `Reads`.
     Write a semantic rule once, in the core; DOIR adds memoization, incrementality and the full profile around it.
   - No `doir.core` module imports another `doir` module, and neither package has a `doir/package.d`; `tools/lint.py` enforces the first.
   - The incremental commit, the query engine, positioned-log ownership by queries, the printer and formatter, and the language server stay in DOIR.

1. **Demand-Driven Queries (rustc Model, DOIR):**
   - The compiler is a collection of pure, memoized queries (`query(Key) -> Value`).
   - Query instances are entities.
     Their keys, values, dependencies and revisions are components, and every component a query writes is listed in its `Outputs` component and removed when the query re-runs with a new value or is evicted.
   - Every semantic pass, type check, lowering, and comptime execution runs on demand; cycle detection is built into the query engine.
   - Comptime reads inside a level are ordered (`C-Order`, `M-Lexical`) and keyed by ⟨entity, lexical position⟩; queries against a frozen level are keyed by entity alone (`L-Freeze`).
     A level over more than one target adds the target to both keys (`T-Split`).

2. **Entity Ids & Renumbering (`E-Remap`):**
   - Entities are natural-number ids (`EntityId`) and may be renumbered.
   - Every renumbering rewrites all holders of entity ids in one step (entity-valued components, attribute values, and query entities included) through libECRS's `remapEntities` hooks.
     It runs only between levels or between edits, when no comptime frame or comptime memory is live, and `std.meta.entity` values never enter memory (`MEM-Escape`).
   - Anything holding an `EntityId` mixes in `ecrs.relation.Relates!n` (`Relates;` for a list) as its first member, naming fixed slots where a name reads better (`Relates!("file", "level")`); never hand-write remap, copy, hash, or equality hooks for entity ids.

3. **Stratified Level Tower (spec Part II §16):**
   - DOIR has no standalone runtime semantics; a level supplies them (`compiler` -> `machine` -> `std` -> source languages).
   - The tower is a DAG of levels joined by `compiler.levels.lower_to` edges (`L-Tower`, `L-Lower`).
   - A level declares both halves of its compilation: `compiler.levels.check(t, name)` (`L-Sema`) and `compiler.levels.lower_to(t, u, passes)` (`L-Lower`), naming compiler-provided or `compiler.levels.bind_pass(f, name)` (`L-Bind`) passes.
     Read the tower from source with a scan (`L-Scan`); never derive it from comptime.
   - Ascent (type deduction, semantic analysis, comptime) evaluates bottom-up; descent (optimizations, lowering) rewrites top-down and retires levels (`L-Erase`).

4. **Abstract Host Services ABI:**
   - Comptime is not bound to VM opcode hacks; host services form a C-compatible thunk table (`roadmap.md` Phase 5).
   - Mizu reaches it through hook instructions and native JIT hosts call the same entries as indirect function pointers; `H-Det` is tested between them.

5. **Bootstrap versus Interface (`H-Boot`, spec Part II §11):**
   - `compiler` holds only the treewalk-interpreted bootstrap and the floor needed by code that cannot name `std`.
   - `std.meta` is the boundary: hooks (one `HostServices` entry each), not code.
     Prefer `std.meta` and keep `compiler` as small as possible.

## Source & Semantics Authority

- `doir.spec.md`: The normative language specification (`docs/minimal-core-spec.md` is its companion interface blueprint for pinned ECRS IDs, `[STD-Machine]`, and pure-DOIR libraries).
  Cite rule tags (`M-Flag`, `R-Unqual`, `L-Stage`, `D-Deduce`, …) in code and commits; rule tags do not count toward the 25-word comment cap.
- `std/standard.doir` and `std/standard.os.doir` (pasted into `std` as `std.os`): The canonical interfaces; `std/standard.emulated.doir` holds the software bodies.
  A target is an architecture ISA (`architectures/architecture.x86.doir`, `architectures/architecture.x86.64.doir`, `architectures/architecture.mizu.doir`, `architectures/architecture.c.doir`, matching `reference/architecture.doir`), a calling-convention ABI (`abis/abi.x86_64.sysv.doir`, `abis/abi.x86_64.preserve_xmm.doir`, `abis/abi.x86_32.sysv.doir`, `abis/abi.mizu.doir`, `abis/abi.c.doir`, matching `reference/abi.doir`), an operating system (`os/os.linux.doir`, `os.freestanding.doir`, `os.c.doir`, matching `reference/operating_system.doir`), and an executable format (`formats/format.elf.doir`, `format.flat.doir`, `format.hex.doir`, `format.mizu.doir`, `format.jit.doir`, `format.c.doir`, matching `reference/format.doir`) pasted into one backend namespace (`OS-Target`); never put format sections or headers in an OS, ABI, or architecture (`O-Format`).
  `tests/legacy/` keeps the legacy compiler's programs, which do not build here.
- If code contradicts `doir.spec.md`, the spec wins unless recorded in Part III (Divergences).
- `roadmap.md` is the build plan; `rustc-architecture.md`, `roslyn-architecture.md`, and `ir-design.md` are references, not mandates.
- `roadmap.md` covers v1 only.
  DOIR v2's canonical roadmap is `/home/j/Dev/DOIR2/roadmap.md`, its rationale is `/home/j/Dev/DOIR2/doir-v2-notes.md`, and its executable Lean specification is `/home/j/Dev/DOIR2/specification/`.
  Put v2 plans there, not here.

## Diagnostics

- Every diagnostic carries at least one annotation (`diagnose.Diagnostic.Annotation`) pointing at the offending item and a hint saying how to fix it (as the annotation's message or the diagnostic's `note`).
- When other items are involved (such as an earlier import in a `WF-Unique` clash or an unclosed `{`), annotate each with the part it plays.
- Diagnostics with no source location still give a hint.
- Python tool errors name the file, line, rule tag (first when matched by `tests/conformance.py`), and a hint.
- Tests of a diagnostic assert on its annotations and hint, not only on its kind and count.

## DOIR-specific conventions

- Name DOIR identifiers in `snake_case`, with function and type aliases ending `_t` (`modifier_t`); D names mirroring `standard.doir` or the spec keep their spec spelling.
- Document `export`ed DOIR declarations and `reference/` interfaces (when not plain from name and type) with a `//` comment directly above the declaration, plus a top-of-file comment; generate docs with `uv run tools/doir_doc.py` and check with `--check`.
- Spec-required wrappers (such as `RF-Wrapper` in `std.types` and `std.functions`) are exempt from the no-wrapper rule; mark protocol wrappers `// wrapper: <reason>` in D.
- Prefer grouping components in `source/doir/components` rather than scattering them across files.
- Name DOIR conformance tests `<Rule-Tag>.<case>.accept.doir` or `.reject.doir` (see `tests/conformance.py`).

## Toolchain, layering, and verification

- **LDC only**, explicit `tests/runner.d`, no `Nullable` of a slice, and `@nogc nothrow:` does not propagate into non-template structs/unions.
- **Layering:** Put code in the lowest library that has everything it needs; never import `core.sys.*` or `core.stdc.*`; use `bc.platform.asShared`, `fp.lifecycle.Owned`/`equal`/`contentHash`, and `ecrs.context.getForWriting`/`findForWriting`/`ensureComponent`/`setComponent` for in-place component writes; update `PUSHED` in every package's `tools/lint.py` when pushing a pattern down.
- **Verification:** `validate()` on invariant-bearing structs; seeded tests with `fp.algorithms.Random` and `fp.testing.limitAllocations`; `doir.simulation` (`bin/doir-simulate`) for incremental edit/refusal/renumbering checks (replay failures with `--seed S --seeds 1 --trace` and turn them into module tests); `version(unittest)` for test-only code; ~100% coverage; fix bugs you find with a test.
