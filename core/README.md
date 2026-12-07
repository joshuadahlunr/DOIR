# DOIRcore (`doir-core`)

The embeddable waterfall compiler and JIT for DOIR's core profile (`P-Core`), written in `-betterC` D on [libfp](https://github.com/doir-lang/libfp), [bc-threads](https://github.com/doir-lang/bc-threads), [libdiagnose](https://github.com/doir-lang/libdiagnose), and [libECRS](https://github.com/doir-lang/libECRS).

## Mental model and constraints

- **Waterfall, not queries:** Evaluates declarations once in lexical order with no query engine, revisions, or incrementality.
  Forward references evaluate their target on demand (`R-Order`), and dependency cycles report their chain (`Q-Cycle`).
- **One declaration per entry point:** Every semantic entry point operates on a single declaration and accepts an optional `ReadLog` (null when running standalone).
  The full DOIR compiler calls these same entry points inside its memoized queries and turns each `ReadLog` into query dependencies.
- **Core profile (`P-Core`):** Fixed four-level tower (builtin block, intrinsic host `machine`, `std`, and the program).
  Calls requiring the full tower or DOIR-source backends are diagnosed as `P-Core` with a hint naming the full compiler.
- **No separate syntax tree:** The parser writes entities and components directly into an `ecrs.context.Context` through `doir.core.builders`, with relative `SourceSpan`s resolved lazily on diagnostic reporting.
- **Nothing above it:** No `doir.core.*` module may import any other `doir.*` module, and there is no `doir/package.d` (the `doir` package root is shared with DOIR).
- **LDC only:** Inherits the `-betterC` and LDC-only requirement from `libfp`.

## Quick start

```d
static import doir.core.evaluation;
static import doir.core.parse;
static import doir.core.positions;
static import doir.core.semantics;
static import doir.core.strings;
static import ecrs.context;

extern(C) int main() {
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);

	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);

	doir.core.positions.Positions positions;
	scope(exit) doir.core.positions.free(positions);

	auto parsed = doir.core.parse.parse(store, strings, positions, "x : _ = 42\n");
	if (parsed.isNull) return 1;

	auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
	scope(exit) doir.core.evaluation.free(evaluation);
	if (!doir.core.evaluation.addLevel(evaluation, parsed.get.root)) return 1;
	if (!doir.core.evaluation.evaluateFile!((ref state, decl) => doir.core.semantics.evaluate(state, decl, null))(evaluation, parsed.get.root)) return 1;
	return 0;
}
```

See [tests/check.d](tests/check.d) for a complete driver that loads the prelude (`compiler`, host `machine`, and `std`), pastes files, and reports syntax and semantic diagnostics.

## File map

Files are listed in recommended reading order: leaf infrastructure and parsing first, then the ECRS component data model, and finally the semantic passes up to the top-level evaluator.

### Parsing, storage, and infrastructure (`source/doir/core/`)

| Path | Module | Role |
| --- | --- | --- |
| [source/doir/core/limits.d](source/doir/core/limits.d) | `doir.core.limits` | Normative implementation limits (`IL-Limit`). |
| [source/doir/core/strings.d](source/doir/core/strings.d) | `doir.core.strings` | Interned string table mapping text to numeric `StringId`s. |
| [source/doir/core/positions.d](source/doir/core/positions.d) | `doir.core.positions` | Order-key lexical `Position`s supporting insertion without renumbering neighbors. |
| [source/doir/core/logs.d](source/doir/core/logs.d) | `doir.core.logs` | Position-ordered, owner-tagged effect log storage (`C-Order`, `M-Lexical`). |
| [source/doir/core/diagnostics.d](source/doir/core/diagnostics.d) | `doir.core.diagnostics` | Entity-addressed semantic diagnostics with annotations and fix hints. |
| [source/doir/core/syntax/tables.d](source/doir/core/syntax/tables.d) | `doir.core.syntax.tables` | Generated Unicode/identifier character tables from `../doir.peg` (do not hand-edit). |
| [source/doir/core/syntax/lexer.d](source/doir/core/syntax/lexer.d) | `doir.core.syntax.lexer` | Tokenizes DOIR source text (including trivia) following `../doir.peg`. |
| [source/doir/core/builders.d](source/doir/core/builders.d) | `doir.core.builders` | Entity/component builders called by the parser for every declaration form. |
| [source/doir/core/syntax/errors.d](source/doir/core/syntax/errors.d) | `doir.core.syntax.errors` | Syntax error codes, descriptions, and expected-token formatting. |
| [source/doir/core/syntax/literals.d](source/doir/core/syntax/literals.d) | `doir.core.syntax.literals` | Numeric and string literal decoding for the parser. |
| [source/doir/core/syntax/parser.d](source/doir/core/syntax/parser.d) | `doir.core.syntax.parser` | Recursive-descent PEG parser with parallel `skim`, `describe`, `apply`, and `build` modes. |
| [source/doir/core/parse.d](source/doir/core/parse.d) | `doir.core.parse` | One-shot file parse into an `ecrs.context.Context` with relative spans. |
| [source/doir/core/locations.d](source/doir/core/locations.d) | `doir.core.locations` | Derives absolute file ranges on demand by summing relative `SourceSpan`s up the `Parent` chain. |
| [source/doir/core/paste.d](source/doir/core/paste.d) | `doir.core.paste` | Expands `compiler.paste_file` declarations into the enclosing block before evaluation. |
| [source/doir/core/testing.d](source/doir/core/testing.d) | `doir.core.testing` | Test-only helpers compiled under `-unittest`. |

### Components (`source/doir/core/components/`)

| Path | Module | Role |
| --- | --- | --- |
| [source/doir/core/components/source.d](source/doir/core/components/source.d) | `doir.core.components.source` | `SourceSpan`, `SourceAnnotation`, and recovered `SyntaxErrors`. |
| [source/doir/core/components/ast.d](source/doir/core/components/ast.d) | `doir.core.components.ast` | Parser binding components and unresolved `Lookup*` path components. |
| [source/doir/core/components/semantics.d](source/doir/core/components/semantics.d) | `doir.core.components.semantics` | Components written during evaluation and comptime folding. |
| [source/doir/core/components/types.d](source/doir/core/components/types.d) | `doir.core.components.types` | Type structure (`Pointer`, `FunctionInputs`) and ABI symbol names. |
| [source/doir/core/components/effects.d](source/doir/core/components/effects.d) | `doir.core.components.effects` | Positioned effect logs and frozen cross-level components (`L-Freeze`). |

### Semantics, typing, and host (`source/doir/core/`)

| Path | Module | Role |
| --- | --- | --- |
| [source/doir/core/evaluation.d](source/doir/core/evaluation.d) | `doir.core.evaluation` | Waterfall `Evaluation` state, on-demand cycle stack, `ReadLog`, and file/level registry. |
| [source/doir/core/resolution.d](source/doir/core/resolution.d) | `doir.core.resolution` | Qualified and unqualified name/alias resolution across blocks and levels. |
| [source/doir/core/modifiers.d](source/doir/core/modifiers.d) | `doir.core.modifiers` | Positioned flag modifiers (`M-Flag`), validation, and level freezing (`L-Freeze`). |
| [source/doir/core/types.d](source/doir/core/types.d) | `doir.core.types` | Bit layout calculation, structural identity, type-former memoization, and discriminators. |
| [source/doir/core/bootstrap.d](source/doir/core/bootstrap.d) | `doir.core.bootstrap` | Level-0 builtin folding (`compiler.base_type`, `compiler.pointer`, floor modifiers). |
| [source/doir/core/typing.d](source/doir/core/typing.d) | `doir.core.typing` | Literal fitting, call typing, parameter deduction (`D-Deduce`), defaults, and construction. |
| [source/doir/core/machine.d](source/doir/core/machine.d) | `doir.core.machine` | Intrinsic host `machine` namespace source (`T-Intrinsic`) at the host's widths and byte order. |
| [source/doir/core/primitives.d](source/doir/core/primitives.d) | `doir.core.primitives` | Comptime bodies of machine integer, float, conversion, and overflow primitives. |
| [source/doir/core/host_names.d](source/doir/core/host_names.d) | `doir.core.host_names` | Generated `HostServices` hook names from `../reference/host.doir` (do not hand-edit). |
| [source/doir/core/host.d](source/doir/core/host.d) | `doir.core.host` | `HostServices` C-ABI hook table (`H-Services`) shared by folding, Mizu, and the JIT. |
| [source/doir/core/folding.d](source/doir/core/folding.d) | `doir.core.folding` | Comptime call folding: host hooks, straight-line inlining, and `std.if` splicing. |
| [source/doir/core/profile.d](source/doir/core/profile.d) | `doir.core.profile` | Core profile (`P-Core`) checks rejecting full-compiler-only constructs. |
| [source/doir/core/semantics.d](source/doir/core/semantics.d) | `doir.core.semantics` | Top-level semantic entry points (`evaluate`, `evaluateBlock`) and decided rule tags. |

### Tests and tools

| Path | Role |
| --- | --- |
| [tests/check.d](tests/check.d) | `bin/doir-core` conformance check driver (`--config=check`). |
| [tests/runner.d](tests/runner.d) | `-betterC` unittest runner (add new modules with unittests here). |
| [tests/primitives.d](tests/primitives.d) | `bin/doir-core-primitives` driver for machine primitive differential tests. |
| [tests/primitives.py](tests/primitives.py) | Differential checker comparing `primitives.d` against spec rules and `../tests/software_float.py`. |
| [tools/gen_host.py](tools/gen_host.py) | Generates and checks `source/doir/core/host_names.d` from `../reference/host.doir`. |
| [tools/lint.py](tools/lint.py) | Enforces layering (`LAYER-Import`) and the rules in [AGENTS.md](AGENTS.md). |
| [tools/doctest.py](tools/doctest.py) | Compiles and runs every DDoc example and reports missing docs. |
| [tools/wasi.py](tools/wasi.py) | Builds and runs unittests on `wasm32-wasi` (threaded or `--single-threaded`). |
| [tests/wasi/](tests/wasi/) | Browser and Node WASI worker harness. |

## Building and testing

Requires [dub](https://dub.pm), LDC, Python 3.11+, and `uv` (for the parent conformance runner).

```sh
dub test --compiler=ldc2                                  # build and run unittests
python3 tools/gen_host.py --check                         # verify host_names.d is up to date
python3 tests/primitives.py                               # machine primitives differential test
dub build --config=check --compiler=ldc2                  # build bin/doir-core
uv run ../tests/conformance.py --checker bin/doir-core --profile core
python3 tools/doctest.py                                  # compile and run all DDoc examples
python3 tools/lint.py                                     # check AGENTS.md and layering rules
```

## WebAssembly

```sh
python3 tools/wasi.py --node                     # threaded wasm32-wasip1-threads under Node
python3 tools/wasi.py --node --single-threaded   # single-threaded wasip1 fallback
python3 tools/wasi.py --serve                    # threaded browser test runner
```

Threaded WASI builds require an LDC newer than 1.43 (with [ldc-developers/ldc#5268](https://github.com/ldc-developers/ldc/pull/5268)); set `DC` or pass `--single-threaded`.

## Contributing

Read [AGENTS.md](AGENTS.md) for DOIRcore's architectural boundaries, diagnostics rules, and code conventions, and `../doir.spec.md` for normative language rules.
