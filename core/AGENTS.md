# Agent guidelines for DOIRcore

DOIRcore (`doir-core`, modules `doir.core.*`) is the embeddable DOIR compiler: the builders, a one-shot parser, the semantics run once in lexical order, a native JIT for the machine it runs on, and `std` built in as native code.
It is the core profile of `../doir.spec.md` (`P-Core`, `T-Intrinsic`, `L-Embed`); DOIR, the directory above, is the full profile built on it (`P-Full`).
`../roadmap.md` Phases 4, 5, 8, 10, 11, 13 and 18 are its build plan, and `../doir.spec.md` is normative for it as for DOIR.
Read `STYLE.md` before writing or reviewing code.

## Commands

| Check | Command |
| --- | --- |
| Unittests | `dub test --compiler=ldc2` |
| Documentation examples | `python3 tools/doctest.py` |
| Layering, naming, style | `python3 tools/lint.py` |
| Generated host names | `python3 tools/gen_host.py --check` |
| Machine primitives | `python3 tests/primitives.py` |
| Core `std` & live `std.os` suite | `dub build --config=std-suite --compiler=ldc2 && bin/doir-core-std-suite` |
| Native vs emulated float parity | `python3 tests/float_parity.py` |
| Core conformance | `dub build --config=check --compiler=ldc2 && uv run ../tests/conformance.py --checker bin/doir-core --profile core` |
| C99 embedding (`libdoir_core`) | `python3 tests/embed_test.py` (add `--wasi` or `--wasi-only` for `wasm32-wasip1`) |
| JIT performance budget | `python3 tests/jit_budget.py` (`--update-baseline` to refresh `tests/jit_budget.json`) |
| Coverage | `python3 tools/coverage.py` |
| wasm32-wasi (single-threaded) | `python3 tools/wasi.py --node --single-threaded` |
| wasm32-wasi (threaded) | `python3 tools/wasi.py --node` |

`tools/lint.py` and `tools/doctest.py` enforce the mechanical rules (imports, layering, 70-line functions, recursion bounds, comment formatting, and public DDoc examples).

## The core

- **A waterfall, not queries (`../roadmap.md` Principle 10).**
  Evaluate in lexical order, once, with no query engine, revisions or dependency edges; a forward reference evaluates its declaration on demand (`R-Order`), and a stack of declarations being evaluated reports a cycle with its chain (`Q-Cycle`).
- **One declaration per entry point.**
  Every entry point works on one declaration and takes an optional read log of the entities it read, null when the core runs alone; DOIR's queries call it and record the log as their `Reads`.
  Write each semantic rule once, here.
- **Nothing above it.**
  No `doir.core` module imports another `doir` module (`tools/lint.py` reports one as `LAYER-Import`), and there is no `doir/package.d`, since the root package `doir` is shared with DOIR.
  The incremental commit, the query engine, the printer and formatter, and the language server belong to DOIR.
- **Mizu JIT, Core JIT, and C99 embedding (`libdoir_core`).**
  `DOIRcore` ships with **Mizu JIT** (`doir.core.mizu_jit`, with `libffi` closures for `doir_address_of` on native OSes) and **Core JIT** (`doir.core.{emission, jit_loader, emit, jit_native}`, compiling through DOIR-source backends such as `architectures/architecture.x86.doir` + `abis/abi.x86_64.sysv.doir` + `os/os.comptime.doir` + `formats/format.jit.doir` into W^X `RX` memory).
  `doir.core.capi` and `include/doir_core.h` expose both tiers over a unified opaque `doir_context_t*` handle (`libdoir_core.{a,so}` and `bin/wasi/libdoir_core.a` via `tools/build_capi.py`) without embedding `.doir` sources; full `DOIR`'s `libdoir` (`include/doir.h`) extends the same handle for **Full JIT** (`P-Full`, custom towers, and incremental re-JIT).
- **The core profile.**
  A call the core profile rejects is reported as `P-Core`, annotated at the call, with a hint saying the program needs the full compiler.
  DOIR evaluates with `Evaluation.profile` set to `Profile.full`, which rejects nothing, and folds the bodyless `compiler` builtins the core does not through `Evaluation.builtinHook`; the core never implements those itself.
  A tower that is a DAG rather than a chain sets which levels each level sees with `Evaluation.setBelow`; without it each level sees every level added after it.
- **Generated code.**
  `source/doir/core/syntax/tables.d` comes from `../doir.peg` through `../tools/gen_tables.py`; never hand-edit it.

## Diagnostics

- Every diagnostic carries at least one annotation pointing at the offending item, and a hint saying how to fix it, as that annotation's message or as the diagnostic's `note`.
- When other items are involved, point an annotation at each, saying what part it plays.
- Tests of a diagnostic assert on its annotations and hint, not only on its kind and count.

## Toolchain and `-betterC` gotchas

- **LDC only.** `libfp` refuses DMD.
- **`tests/runner.d` is explicit.** `-betterC` has no unittest runner, so add every new module with unittests to `tests/runner.d` or its tests silently do not run.
- **No `Nullable` of a slice.** Return `std.typecons.Nullable` only of a struct or pointer, never a slice or non-aggregate value; otherwise `toHash` pulls in druntime and breaks `-betterC` / MSVC linking.
- **`@nogc nothrow:` propagation.** Do not repeat `@nogc nothrow` on declarations covered by a label (including inside `version` and `static if`), but members of non-template structs/unions and hooks of non-template structs inside functions or `unittest` must state them explicitly.

## Layering

DOIRcore sits just below DOIR: `libfp` at the bottom, `bc-threads` on it, `libdiagnose`, `libECRS`, `Mizu` and `bc-fetch` on those, `DOIRcore` on all of them but `bc-fetch`, and `DOIR` on `DOIRcore`.

- Put code in the lowest library that has everything it needs; keep `DOIRcore` to the language's semantics and JIT.
- Never import `core.sys.*` or `core.stdc.*` or call OS APIs directly; reach the OS and C runtime through `libfp` and `bc-threads`.
- View a plain field atomically through `bc.platform.asShared`, hold owned memory through `fp.lifecycle.Owned`, and compare and hash through `fp.lifecycle.equal` and `fp.lifecycle.contentHash` (never `memcmp` or raw struct bytes).
- When a pattern moves into a lower library, add the old pattern to `PUSHED` in every package's `tools/lint.py` with the replacement as its hint.

## Verification and bugs

- Give every data structure with invariants a `validate` function asserted at write and read boundaries (`python3 tools/lint.py --report` prints asserts per function).
- Give every stateful structure or input function a seeded test using `fp.algorithms.Random` and `fp.testing.limitAllocations`, checking against a simple model and verifying refused calls leave arguments unchanged.
- Put test-only helpers inside `version(unittest)` in D and in test files in Python; prefer merging new cases into existing tests covering the same section.
- Keep test coverage as close to 100% as possible (`python3 tools/coverage.py`); every uncovered line needs a reason.
- If you find a bug while working, fix it with a test that would have caught it rather than only reporting it, unless the fix would take a long time.
