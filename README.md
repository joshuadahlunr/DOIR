# DOIR

Query-driven incremental compiler, formatter, printer, and LSP server for DOIR, built in `-betterC` D on top of `doir-core`, `libECRS`, `libdiagnose`, `bc-threads`, `bc-fetch`, and `libfp`.

## Architecture

DOIR stores source files, AST declarations, query memos, dependencies, and diagnostics as entities and components in a single `ecrs.context.Context`:

- **Query engine (`doir.query`):** Salsa-style revisioned demand-driven computation with early cutoff, reverse dependency edges (`ReadBy`), parallel worker batches (`demandEach`), cycle detection (`Q-Cycle`) with frame-scoped fallbacks, and replayable diagnostics (`ReportingReads`).
- **Incremental source commits (`doir.source`):** Whole-file and single-block incremental parsing with Myers LCS reconciliation, chunked parallel skimming for large files, order-maintenance lexical positions (`C-Order`), and transactional rollback on allocation refusal.
- **Semantic checks & schedules (`doir.checks`, `doir.names`, `doir.effects`, `doir.imports`, `doir.schedules`):** Memoized per-block name indices, ordered effect logs and freezing (`L-Freeze`), cross-file imports, and memoized schedule systems (`WF-Term`, `WF-Order`, `B-Tail`, `D-Return`, `L-Scan`, `L-Sema`, `L-Bind`, `L-Entry`).
- **Formatter, printer, & LSP (`doir.format`, `doir.printer`, `doir.lsp.*`):** Canonical source formatting, AST-to-source printing, and a JSON-RPC language server with incremental sync, semantic tokens, hover, completion, definitions, formatting, inlay hints, and quick-fix code actions.

## Building & Testing

Requires LDC (`ldc2`).

```sh
dub build --config=doir --compiler=ldc2
dub test --compiler=ldc2
python3 tests/doctest.py
python3 tools/lint.py --report
uv run tests/conformance.py
uv run tests/parse_diff.py
uv run tests/software_float.py
uv run tests/lsp_test.py
dub build --config=simulate --build=unittest --compiler=ldc2 && bin/doir-simulate --seeds 20 --steps 50
```

## File Map

| Path | Role |
| --- | --- |
| `source/main.d` | CLI entry point (`check`, `format`, `print`, `bench`, `--lsp`) |
| `source/doir/query/package.d` | Public re-export of the query engine |
| `source/doir/query/types.d` | `QueryEngine`, thread state, gate sharing, `initialize`/`create`/`free`, `validateInvariants` |
| `source/doir/query/runtime.d` | Active-query reads, outputs, diagnostics, inputs, change log, renumbering |
| `source/doir/query/execution.d` | Memoization, validation, cycle handling, eviction, parallel `demandEach` |
| `source/doir/query/tests.d` | Unit tests for the query engine |
| `source/doir/source/package.d` | Public re-export of incremental source commits |
| `source/doir/source/files.d` | File entities, text storage, syntax error reporting, `validateInvariants` |
| `source/doir/source/commits.d` | Whole-file and block commits, LCS reconciliation, chunked skimming |
| `source/doir/source/tests.d` | Unit tests for source commits and incremental edits |
| `source/doir/components/` | ECRS components (`query.d`, `source.d`, `levels.d`, `lowering.d`) |
| `source/doir/engine/` | Source location resolution (`locations.d`) and effect log helpers (`logs.d`) |
| `source/doir/checks.d` | Semantic checks (`BlockChecks`, `ContextOf`, `ChildContexts`) |
| `source/doir/names.d` | Memoized per-block name index (`EntriesByName`, `entryNamed`) |
| `source/doir/effects.d` | Ordered effect logs, flag/overload folding, level freezing |
| `source/doir/imports.d` | Cross-file import queries and `WF-Unique` checks |
| `source/doir/schedules.d` | Memoized system schedules (`Memo`, `runSystem`, `whenChangedAt`) |
| `source/doir/format.d` | Source formatter (`format`, `Formatted`, `validateInvariants`) |
| `source/doir/printer.d` | AST-to-DOIR source printer (`print`) |
| `source/doir/bench.d` | Incremental commit and query benchmarks |
| `source/doir/simulation.d` | Randomized property-based simulation harness |
| `source/doir/lsp/` | LSP server (`server.d`, `session.d`, `store.d`, `positions.d`, `tokens.d`) and 14 feature handlers under `features/` |
| `core/` | `doir-core`: embeddable waterfall JIT, lexer, parser, and standard library |
| `docs/` | Profiling guide (`profiling.md`) and companion minimal-core blueprint (`minimal-core-spec.md`) |
| `mizu/` | Mizu VM submodule (with 32 × 128-bit SIMD `mizu.vector.*` and scalar `f16`/`bf16`) |
| `tests/` | Unit test runner (`runner.d`), doctest runner, conformance, differential parse, float, and LSP integration suites |
| `tools/` | `lint.py`, `coverage.py`, `gen_tables.py`, `doir_doc.py`, `gen_textmate.py` |
