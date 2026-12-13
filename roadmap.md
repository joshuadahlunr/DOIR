# Roadmap: DOIRcore and the Query-Driven DOIR Compiler

Phased construction plan for two libraries.
**DOIRcore** (`core/`, modules `doir.core.*`) is the embeddable one: a small, fast waterfall compiler that takes the IR the builders write (or a whole file it parses in one pass), does the full semantics in lexical order with no query engine, and JITs the whole program or one function for the machine it runs on, with `std` built in as native code (`P-Core`, `T-Intrinsic`, `L-Embed`).
It is what a program links to get DOIR scripting.
**DOIR** (this directory) is the full compiler built on it: queries, incremental edits, the language server, the tower of levels, backends written in DOIR, several targets per build, and output to files (`P-Full`).
Phases 1–3 built DOIR's front end.
The core's phases (4, 5, 8, 10, 11, 13 and 18) are interleaved with DOIR's (6, 7, 9, 11, 12 and 14–20), each placed where the first phase that needs it can use it: Phase 5's semantics come before DOIR's emission and comptime (Phases 6 and 7), and the native backend, native `std`, the module system, user-defined passes, and embedding (Phases 8, 10, 11, 12 and 13) wait until Phase 7 has made the host ABI callable, which the graphics backend (Phase 16) and its chapter wait on.

Architectural reference: [rust-lang/rust](https://github.com/rust-lang/rust) (`compiler/`; see `rustc-architecture.md`).  
Data-structure reference: Dahl & Harris, *An Argument for the Practicality of Entity Component Systems as the Primary Data Structure for an Interpreter or Compiler*, Onward!
'25 ([doi:10.1145/3759429.3762622](https://doi.org/10.1145/3759429.3762622)).  
Editor reference: [dotnet/roslyn](https://github.com/dotnet/roslyn) (IDE semantic model and the green/red reuse idea only; DOIR parses into the entity store, not a separate syntax tree).  
Legacy behavior reference: [doir-lang/DOIR/tree/D](https://github.com/doir-lang/DOIR/tree/D).  
Companion minimal-core blueprint: [`docs/minimal-core-spec.md`](docs/minimal-core-spec.md) (concrete pinned-ID ECRS component table `1..21`, Level-0 `compiler.attributes` + `compiler.builder`, `[STD-Machine]` infinite-register Mizu + GPU mapping, 50-op Mizu SIMD / 28-op `std.vector`, `Q-Library`, and pure-DOIR library proofs).  
`rustc-architecture.md`, `roslyn-architecture.md` and `ir-design.md` are references, not mandates: a phase that cites one adopts only the part it names, and where one disagrees with this roadmap or `doir.spec.md`, the roadmap and spec win.

---

## Architectural Principles

1. **Pull, Don't Push (DOIR):** Results are requested via memoized queries (`query(Key)`), calculated on demand, and cached.
   A query instance is itself an entity: its key, value, dependencies and revisions are components, so the store holds the engine's state along with the program's.
2. **Names Denote Bindings; Registers Are Internal:** Source declarations bind entity ids (`EntityId`, a natural number) representing bindings.
   Virtual registers (temporaries) and physical registers are allocated and coalesced internally.
3. **Levels Are Stratified:** Ascent (sema/comptime) and descent (lowering/emission) are strictly level-indexed (`L-Stage`, `L-Freeze`, `L-Erase`).
4. **Bootstrap Is Not the Interface (`H-Boot`):** `compiler` is the treewalk-interpreted minimum that gets a first implementation off the ground; `std.meta` is the hook surface every comptime host implements once, as `HostServices` entries that a mizu instruction or a JIT call reaches (`H-Hook`).
   `compiler` keeps only that minimum and the floor that code unable to name `std` needs, since DOIR must work without `std`.
   Mizu is the first comptime host (Phase 7) and the core's JIT the second (Phase 10), both over the core's table (Phase 5), and `H-Det` is tested between them.
   Every other name moves toward `std.meta`, never the other way.
5. **The Editor Is a Consumer, Not an Afterthought:** Source locations, statement-level recovery, and token-level highlighting only pay for themselves if something reads them.
   The LSP is that consumer, and once its comptime-aware features land (Phase 7) it is the strictest test of position-keyed comptime state (`C-Order`, `L-Freeze`).
6. **Components Are the Tree:** The parser builds binding entities directly through the builders (`core/source/doir/core/builders.d`).
   There is no separate syntax tree.
   Components stay plain data with entity ids in place of pointers, and a node has one `Parent`: a shared, multi-parent green tree would bring back the duplication and serialization problems the ECS design avoids.
   Node kinds and states are valueless tags, and passes are systems over the entities carrying a component set.
   Every IR lives in this one store: its nodes are entities, its edges are relation components, and every component that was not written by an input commit (a parse and the location pass that follows it, or a level freeze) is owned by the query that produced it.
   Source-visible relations (block contents, scopes) hold only declarations.
   Trivia never becomes an entity.
7. **Edits Preserve Identity:** A reparse keeps the entity id of every declaration it can match to the previous parse and replaces only the components of declarations that changed, so memos keyed by unchanged entities stay valid without any change marking.
   Declaration order is an order key rather than an ordinal, so an insertion reorders nothing else, and source spans are untracked reads, so moving text re-runs only the comptime evaluations that read their own source location (`AT-Source`).
   Absolute locations are derived, and only diagnostics, the editor and those evaluations read them.
8. **A Target Is a Library, Not a Fork:** A backend is an ordinary DOIR namespace over the host ABI (`T-Sig`, `H-Hook`), and the tower is values too: `compiler.levels.make` makes the backend a level, `compiler.levels.check` adds to the semantic analysis a level runs over its own entities (`L-Sema`), and `compiler.levels.lower_to` edges with their own passes lower one level onto another (`T-Value`, `L-Lower`).
   Adding a target means writing a backend and its edges, not editing the compiler, and a build may have several targets at once.
   The one exception is the target the core builds in for the machine it runs on (`T-Intrinsic`), which the core profile runs on and which is the full compiler's default.
9. **Every Claim Names the Chapter That Measures It:** A design property is stated with the rule tag that defines it and the phase that produces the artifact that tests it.
   A claim with no phase behind it is future work, not a goal.
10. **Core Is a Waterfall, DOIR Is Its Memo:** DOIRcore evaluates a file in lexical order, once, with no query engine, no revisions and no dependency edges, because a JIT pays for every structure it builds.
    Each of its entry points works on one declaration and takes an optional read log, a list of the entities it read, which is null when the core runs alone.
    DOIR calls those entry points from inside its queries and turns the read log into the query's `Reads`, so the semantics are written once, in the core, and DOIR adds only memoization, incrementality and the parts of the language the core profile leaves out.
    Nothing in the core imports a DOIR module; the incremental commit, the query engine and the language server stay in DOIR.

## Architecture Blueprint

```
 DOIR (full profile, P-Full)
 ┌──────────────────────────────────────────────────────────────────────────┐
 │  [ Source Files ] ─► [ Rope, Per-Block Reparse, Reparse Match ] ─► [ LSP ] │
 │                                   │  ChangedAt, E-Remap                    │
 │                                   ▼                                        │
 │                 [ Query Engine: memos, Reads, cutoff, workers ]            │
 │                                   │                                        │
 │      [ L-Scan Tower ]  ascent (sema, comptime)  ·  descent (passes)        │
 │      DOIR-source backends τ₁, τ₂ …, bundles, sections, files (O-*)         │
 └───────────────────────────────────┬──────────────────────────────────────┘
                                     │ per-declaration calls, read logs → Reads
 DOIRcore (core profile, P-Core)     ▼
 ┌──────────────────────────────────────────────────────────────────────────┐
 │  [ Builders ] ◄─ [ One-Shot Lexer / RD Parser ]      Entity Store (libECRS)│
 │        │                                                                   │
 │        ▼                                                                   │
 │  [ Waterfall Sema: resolve, deduce, layout, effect logs, comptime ]        │
 │        │                    ▲ HostServices (H-Services)                    │
 │        ▼                    │                                              │
 │  [ Linear IR ─► Register Allocation ─► Native Encoder ] ─► JIT memory      │
 │        intrinsic host target and intrinsic std (T-Intrinsic)               │
 │        Mizu lowering as the portable fallback and second host (H-Det)      │
 │  JIT API: compile all · compile one function, callees lazily (L-Embed)     │
 └──────────────────────────────────────────────────────────────────────────┘
```

---

## Build Phases

### Phase 1: Query Engine & Entity Store
- **Goal:** Implement the memoized query runtime and the entity store for bindings.
- **Reference:** `rustc_middle/src/query` (`QueryJob` cycle stack) and `rustc_middle/src/dep_graph` (early cutoff) in rustc; Salsa's revision scheme (`verified_at`/`changed_at`) for lazy validation; `ecrs/datalog.d` in libECRS, whose `Program` already owns its derived relations and re-evaluates on component `generation`.
  The engine is `source/doir/engine/` (it grew from the former `reference/query.d`, whose linear key scan became a hashtable over the key components); programs use it through the modules directly under `source/doir/`.
- **Deliverables:**
  - Query entities: each query instance is an entity carrying its key, its value, a `Reads` relation to the entities and query entities it read, and an `Outputs` list of the (entity, component type) pairs it wrote.
    Lookup by key is a key component array sorted into a hashtable; it is rehashed after a renumbering.
    Memo tables are therefore ordinary components, and `E-Remap` covers them through libECRS like any other.
  - Revisions instead of colours: a global revision bumped once per batch of input changes; `ChangedAt` on each input entity (source declarations and blocks), set when an input commit replaces its components; `Verification` and `ChangedAt` on each query entity.
    A demanded query verified in the current revision is reused.
    Otherwise it is reused if no dependency has `ChangedAt` after its `Verification`, and re-run if one has.
    A re-run whose value equals the old one keeps its old `ChangedAt` (early cutoff), so its dependents still verify.
    Validation is lazy: an edit walks no dependency edge.
  - Ownership: when a query re-runs, the components in its `Outputs` list are removed before it runs again; when it is evicted, they are removed along with the entities it created.
    Overlays (analyses, `VirtualReg`, interned types) and graph IRs (the interference graph, and any e-graph a later phase builds) are owned this way.
  - Stable created ids: an entity a query creates is identified by (query entity, creation sequence number), as rustc's `create_def` derives a `DefPathHash` from parent and disambiguator.
    A re-run hands back the same entity for the same sequence number, so a value holding created ids compares equal and early cutoff still fires; entities a re-run no longer creates are removed.
    A created entity carries a `Provenance` component naming the entity it was derived from, so a diagnostic about it resolves to a source location.
  - Dependency granularity: a dependency is on a whole entity, so a query that reads only `x`'s `Name` re-verifies when `x`'s value changes, and early cutoff absorbs the cost.
    Per (entity, component type) dependencies are the refinement if profiling shows the extra re-runs matter.
  - Cycle detection: a stack of active query entities; a demand for a query already on the stack reports the cycle (`Q-Cycle`).
    A query kind may instead declare a cycle fallback, as rustc's `handle_cycle_error` does: structural equivalence assumes a pair under comparison equal, so a recursive type compares equal to itself (`S-Struct`, `TF-Self`).
  - Diagnostics as query results: a diagnostic emitted while a query runs is stored on its query entity and replayed whenever the memo is reused, so a cached answer reports the same diagnostics as a fresh one.
  - `EntityId`: Natural-number entity ids, with a renumbering primitive that rewrites every entity-storing component (attribute values and query entities included) in one step through libECRS's `remapEntities` hooks, run only when no comptime value is live: between levels, and between edits when a reparse maps old ids to new (`E-Remap`).
  - The binding components of `doir.spec.md` Part II §1 (`Name`, `SymbolName`, `Parent`, `Block`, `TypeOf`, `TypeDefinition`, `Alias`, `Pointer`, `FunctionInputs`, `FunctionReturn`, `Call`, `ConstantVal`, `Rank`, `Flags`, `On`), the internal register components indexed by target (`VirtualReg_τ`, `PhysicalReg_τ`; a single-target build has one index), and the `Lowered` relation from an entity to the targets that retired it.
  - Positioned effect logs: comptime-mutable state (`Flags`, attributes, an overload set's `Overloads`) is a log of ⟨position, effect⟩ entries, never overwritten in place.
    A read at position k folds the entries before k in position order (`C-Order`, `M-Lexical`, `L-Freeze`), so demand may evaluate a forward-referenced declaration early (`R-Order`) without an earlier read seeing its effects.
    `freeze_level(n)` folds each log once into the plain component that cross-level queries read by entity alone.
    Positions totally order the declarations of each file.
    Positions are order keys, not ordinals: a declaration kept across a reparse keeps its key, and an inserted one gets a key between its neighbours, so an insertion does not reorder every later log entry.
    Logs are libECRS components with `remapEntities` hooks, so renumbering covers them (`E-Remap`).
  - Imports as finished files (`I-Import`): an import is a query keyed by the file and the importing level, whose value is the imported file evaluated to completion and frozen, its logs folded as `freeze_level` folds a level's, so the importer reads its entities by entity alone and its effects never enter the importer's logs.
    Two levels that import one file each get their own copy (`L-Tower`).
    Its names are visible to every lookup in the importing scope (`R-Order`): a lookup that misses a block's declarations demands that block's imports, as a forward reference demands a declaration.
    An import whose path depends on the lookup it would answer, or two files that import each other, is a cycle (`Q-Cycle`).
    Editing an imported file re-runs its import query, and early cutoff stops at importers whose reads of it are unchanged.
- **Verification:** Recursive and mutually dependent queries resolve or report cycle diagnostics without stack overflows; a renumbering leaves every query answer unchanged up to the permutation; a read before a modifier's position sees the type unmodified even when demand evaluated the modifier first; a read of an imported type on any line, even above the import, sees every modifier the imported file applied; changing one declaration re-runs only the queries that read it, and a re-run query whose value is unchanged does not re-run its dependents; a re-run hands back the same ids for the entities it creates; evicting a query removes everything in its `Outputs` list; a reused memo reports the same diagnostics as the run that produced it.

### Phase 2: Parsing into the Entity Store
- **Goal:** A new, resilient parser, written from scratch for the query architecture, that builds binding entities and their components directly, with a source location on every entity it creates.
- **Reference:** `doir.peg` is the grammar; `tests/doir_check.py` (pe over `doir.peg`) is the conformance oracle.
  `source/doir/parser.d` in `tree/D` is not a base to port: consult it only for which builder calls each declaration form makes and for the edge cases its tests pin down.
- **Deliverables:**
  - A lexer producing a token stream that both the parser and the LSP's highlighting read; the parser's leaves trivia out, since trivia is the gap between the tokens around it, and highlighting asks for it.
    None of its decisions needs the parser's state, so it lexes the whole file before parsing starts.
    The lexer decides what a token is: identifiers and keywords, constants (a `RawString` closed by the run of quotes that opened it), comments, and `Newline` as a token of its own, so a newline inside a `LongComment` is never one.
    It reads a `language` body (`matching_braces`) and a `SourceInfo` as single opaque tokens, since neither is made of DOIR tokens.
    Whether a `Newline` is a `Terminator` depends on the production (`x : T` then `= 5` on the next line is one assignment, and newlines inside `(…)` are whitespace), so the parser decides it, skipping newlines where `doir.peg` has `_` and not where it has `wsc`.
    Characters below `0x80` are classified without decoding UTF-8 or searching the Unicode tables, which identifiers would otherwise spend most of the lexing time on.
    The commit keeps no token array after it finishes: highlighting re-lexes what it shows (Phase 3).
  - A recursive-descent parser over that stream and `core/source/doir/core/builders.d`, rule names matching `doir.peg` so the two can be diffed.
    Each declaration form becomes builder calls (`pushDeclaration`, `pushConstant`, `pushCall`, and the `Lookup*` components for names resolved later), with names interned by `core/source/doir/core/strings.d`.
  - Parsing is an input commit, not a memoized query: like a Salsa input or a rustc `eval_always` query, the edit step reparses the file, matches declarations, writes the parsed components, and sets `ChangedAt` on what changed.
    Matching comes before building: the parse first yields a record per declaration (its key, its hash and its token range), and the builders run only for declarations that are new or whose hash changed, parsing their token range again, so a reparse that changes nothing writes nothing to the store.
    Blocks are still descended, since a declaration's hash leaves out its nested declarations.
    A rebuild writes into the declaration's old parts (its in-place function types and parameters) in order, so their ids survive it; a declaration whose hash is unchanged but whose text moved inside it (a comment) is rebuilt that way without being marked changed, so its parts' spans follow the text.
    Parsed entities are inputs and belong to no query's `Outputs` list, so no re-run can remove them.
    A matched declaration whose text is byte-for-byte unchanged, nested declarations included, and whose order key is kept, is skipped with everything inside it: nothing below it is matched, keyed or written but its own span's offset, so an edit costs the commit only the path of blocks down to it, beside the lexing and parsing of the file.
  - Each declaration gets its lexical position, an order key, when the commit assigns keys after reparse matching, giving the total order within a level that the positioned effect logs and ⟨entity, position⟩ comptime keys need (`C-Order`, `M-Lexical`).
  - Identifier and keyword tables generated from `doir.peg` (`UnicodeIdentifierStart`, `UnicodeIdentifierContinue`, `Keywords`) by a script in `tools/`, so they match the grammar exactly.
  - Locations: every parsed entity gets a `SourceSpan` component, a view (offset from its parent block's start, size) into the file's single source string.
    Absolute locations are not stored: a diagnostic, the editor or an `AT-Source` evaluation derives one when it asks, by adding the spans up the `Parent` chain to the file's root block and finding the line in a table of line starts the file computes on first use after each commit.
    Spans are untracked: no query records a dependency on `SourceSpan`, and a diagnostic names the entity it is about and resolves its location only when reported.
    Moving text therefore invalidates nothing, even within one block, where it does change the spans after it.
    The one tracked read is comptime's: `std.meta.source_location.get` and its siblings (`AT-Source`) depend on the file's text, because a metaprogram can fold a line number into a value, so moving text re-runs those evaluations and nothing else.
    A declaration with a source annotation gets the annotation's `LineColumnRange` (`AT-Source`), which overrides the derived location.
    None of these holds an entity id, so `E-Remap` leaves them alone.
    The file contents and path they slice are held by the file's input entity and outlive its parsed entities.
  - `language` blocks (`I-Language`): the grammar keeps them, and the parser skips the matched braces and reports an `I-Language` error, since this compiler registers no frontend.
    They create no entities.
  - Statement-level recovery: a failed assignment reports a libdiagnose diagnostic at the furthest position reached, skips to the next `Terminator` at the same brace depth (or the enclosing `}`), and parsing continues, so a file with an error still yields its other declarations.
  - File roots: the commit records each file's root block entity; queries read it as an input.
  - Reparse matching: names are single-assignment within a block (`WF-Unique`), so a named declaration's key is its name path, stored as a `PathHash` (`ir-design.md` §4.2).
    A name repeated in the same block, as a namespace reopened there is (`R-Merge`, as `reference/machine.doir` reopens `machine`), adds its occurrence index among the same-named siblings to the key.
    A declaration's hash covers its non-trivia tokens, with each declaration nested in its block replaced by a placeholder, so an edit inside a block changes the nested declaration's hash and not the enclosing one's, and a comment changes no hash.
    Unnamed `_` declarations have no key: within each block, the old and new sequences of them are aligned by that hash (a longest-common-subsequence diff, computed by Myers' algorithm after the common prefix and suffix are stripped, so a small edit to a long block costs near-linear time rather than quadratic), and aligned pairs match.
    Matching runs before order keys are assigned, so a matched declaration carries its order key over and an unmatched one gets a key between its neighbours; when matched declarations are reordered, those along a longest run of increasing keys keep theirs and the rest are re-keyed and marked changed.
    A declaration whose key and hash match the previous parse keeps its entity and components untouched; one whose key matches but whose hash differs keeps its entity, has its parsed components replaced, and gets `ChangedAt` set to the new revision; an unmatched one is a new entity.
    Old entities left unmatched are removed, and a block that loses or gains an entry gets a new `ChangedAt`, so lookups that found a removed name, or that a new name now shadows (`R-Shadow`), re-run.
    Matched declarations are written into their old entities, so the commit needs no `E-Remap` renumbering.
- **Verification:** Parse `standard.doir`, `test.doir`, and `test_call.doir` into binding entities.
  A differential test runs the parser and `doir_check` over the corpus plus a set of malformed files: both accept and reject the same files, and agree on the statement of each syntax error.
  Every parsed entity's derived `ByteRange` slices back to the text of its declaration.
  Reparsing an unchanged file changes no id and no `ChangedAt`; editing one declaration's value changes only that declaration's `ChangedAt`; inserting a blank or comment line above a declaration leaves its order key and `ChangedAt` unchanged and re-runs no query except evaluations that read their own source location (`AT-Source`); editing a comment inside a declaration changes no `ChangedAt`; inserting a declaration re-runs only the lookups through its block, and early cutoff stops there unless the new name shadows one; inserting a `_` declaration between two others matches both of them.
  Reparsing an unchanged file makes no builder call.
  A one-line edit to `standard.doir` commits (lex, parse, match, build, locations) in under 5 ms in a release build, measured by `bin/doir --bench standard.doir`.
  A whole-file commit meets it at this size (0.2 ms median on 2026-10-28) and misses it about thirty times over on a million-line file (162 ms), most of it lexing and parsing, which is why Phase 3 makes commits proportional to the edit.

### Phase 3: Editor Front-End (LSP)
- **Goal:** A language server reading the entity store Phase 2 builds while the compiler is still incomplete, whose keystrokes cost in proportion to the edit rather than the file, up to a file of a million lines.
- **Reference:** Roslyn's IDE-facing semantic model (`dotnet/roslyn`, `src/Features`).
  `tests/doir_check.py` already implements the diagnostics, the namespace walk, and the scope map this phase ports onto components.
- **Deliverables:**
  - The `doir_check` rules (`WF-Term`, `WF-Order`, `D-Return`) ported from its AST walk to queries over `Block`, `Parent`, `Name`, and the `Lookup*` components, reporting through libdiagnose at each entity's `ByteRange`.
  - Highlighting from the lexer's token stream (keywords, literals, comments, whitespace), not from the store: trivia never becomes entities.
    Highlighting is requested by range, and Phase 2 keeps no token array, so the server re-lexes the blocks in view; a whole-file array would be about 11 million tokens and 130 MB on the million-line file, three times the text.
  - A position→entity index for hover and go-to, built per block from block-relative spans when a request reaches the block, so an edit invalidates only the index of the block it is in.
  - The server, one for every editor (`doir lsp`, `source/doir/lsp/`): JSON-RPC 2.0 over stdio with `Content-size` framing, stdout carrying only the protocol, through bc-fetch's `bc.jsonrpc` and its minimal JSON reader and writer `bc.json`, since `-betterC` has no Phobos; `initialize`, `initialized`, `shutdown`, `exit` and `$/cancelRequest`.
    Positions in the encoding the client offers: `utf-8` when it does, as Neovim does, since the store counts bytes, and otherwise `utf-16`, VS Code's only one, converted a line at a time through the rope's line index.
    Incremental `didOpen`/`didChange`/`didClose`, each edit a `commitEdit`, a burst of changes drained before one publish, and an open document shadowing its file on disk for imports (`I-Import`).
    `publishDiagnostics` from `reportSyntaxErrors` and the ported checks, each with its rule tag as `code`, its hint in the message and its other annotations as `relatedInformation`.
    Semantic tokens by range and whole file from the lexer; `documentSymbol` and `foldingRange` from `Block`, `Name` and `SourceSpan`; `definition` and a plain `hover` through the position→entity index and the `Lookup*` components.
  - Where the server stands (2026-10-29): `source/doir/lsp/` has position conversion (`positions`), semantic tokens lexed as they are encoded (`tokens`), the session its handlers share (`session`), the store lookups they make (`store`), a module per feature (`features`), and the server (`server`): lifecycle, both encodings, incremental sync drained before each publish, diagnostics with their rule tag as `code` and hint in the message, semantic tokens by range and whole file, `documentSymbol`, `foldingRange`, `definition` and `hover`, the last two resolving a name outward through the enclosing blocks and then down a dotted path, each block's entries found through a query per block indexing them by name (`doir.names`).
    Hover shows the declaration up to the brace opening its block, then its documentation as `doir_doc` reads it: the comment lines directly above it and its trailing comment.
    `selectionRange` grows from the identifier through the enclosing declarations to the file, and `signatureHelp` lexes back to the innermost open call and lists the parameters of the function type its callee resolves to, the active one counted past deduced parameters, which a call never writes (`D-Deduce`).
    `completion` offers the names of every block enclosing the cursor, an inner one shadowing an outer, and the keywords, or after `a.` the entries of the block `a` resolves to, each through the block's name index; `inlayHint` names the parameter each argument of a call in the range binds, walking only the declarations the range overlaps.
    `typeDefinition` resolves the type a declaration is written with; `documentHighlight` lexes the block declaring the name at the cursor, or the whole file for a namespace's member, which dotted names reach from anywhere, and keeps each name or dotted segment that resolves to the same declaration; `workspace/symbol` matches the open documents' declarations by substring; comments, which are trivia, fold by a lexing pass, each run of comment-only lines and each block comment over several lines.
    `codeAction` offers the quick fixes a diagnostic carries as `diagnose.Diagnostic.Fix`, which the parser attaches where its hint states the edit exactly, as a missing closer's `)` or a split arrow's `->`, and which travel to the client in each diagnostic's `data`; the checks' hints need a choice the author makes, so they offer none.
    Formatting a file the lexer cannot finish shows a warning naming the line, since its empty answer would otherwise look ignored.
    Pull diagnostics (`textDocument/diagnostic`) wait: both editors take pushed ones, and the server already checks only open documents.
    Definition and hover across files wait for the parser to write `Imports` and for a level the server can evaluate them in (`I-Import`).
    Formatting, whole-file, by range and on typing `}`, comes from the lexer's tokens (`doir.format`), so comments survive and a file with parse errors still formats: it indents a tab per open bracket, spaces punctuation as the corpus does and keeps one blank line in a row, changing only whitespace between tokens and leaving multi-line tokens as they are; a range is formatted from the start of the root declaration it begins in.
    Two settings, `doir.format.minify` and `doir.format.semicolons`, read from `initializationOptions` and `workspace/didChangeConfiguration` and offered by both editors' glue: minifying writes the whole file on one line, dropping comments and turning each newline that ends a statement into `;`, and `semicolons` keeps each `;` that ends a statement, replaces it with a line break, or does that and also breaks after a `{` with a statement after it on its line.
    A newline ends a statement where `doir.peg` has `Terminator`: outside parentheses, after a token a statement can end with, and before one that cannot continue it.
    `doir.printer` chooses only tokens and line breaks and has `doir.format` lay them out, so the two cannot disagree; a test formats the corpus and checks that the printer prints the same store before and after.
    `doir.checks` ports `WF-Term`, `WF-Order`, `D-Return`, `B-Tail`, `L-Scan`, `L-Sema`, `L-Bind` and `L-Entry` to queries per block, with a query per block for the context `doir_check` passes down its walk; on the corpus, the support files and `reference/` they report what `doir_check` does, file for file, and `tests/conformance.py --checker "bin/doir --corpus"` passes with the same pending cases as `doir_check`.
    `tests/lsp_test.py` drives the server over the protocol.
    On the million-line file an edit inside a block commits in 0.2 ms, and publishing first took about 300 ms, re-demanding every block's checks, which the engine verifies against every entity they read.
    Three quadratic costs made most of it: `read` searched a query's whole dependency list for a repeat, so a query reading thousands of entries took quadratic time (it now searches the latest 16); each block's context rebuilt its parent's declarations, once per sibling (a block's children are now placed together, by one query per block, `ChildContexts`); and every declaration's line was located whether or not a message needed it.
    With those and the checks run on workers (below), an edit's round trip from `didChange` to `publishDiagnostics` took 32 ms (2026-10-29), and with invalidation pushed along reverse edges (below) it takes 0.5 ms (2026-10-30).
    Check messages name no lines, since a reused memo outlives edits that move its declarations; the diagnostic's location and its annotations, such as where a name read too early is bound, are located when it is reported.
    Opening the 14-million-line file took 495 s before the framing read a message's body into room made once from its `Content-size`, instead of regrowing its buffer by an exact copy every 64 KiB, and takes 41 s since: 29 s committing, 6 s in the first checks, the rest decoding the JSON.
  - Editor glue, in `editors/`: for Neovim (0.11 or later) an `lsp/doir.lua` config for `vim.lsp.enable`, filetype detection and a `commentstring`, highlighting coming from semantic tokens; for VS Code an extension (TypeScript, confined to `editors/vscode/`) that registers the language, its comment and bracket configuration, a baseline TextMate grammar whose keywords are generated from `doir.peg`, and starts `doir lsp` through `vscode-languageclient`.
    A Python harness (`tests/lsp_test.py`) drives `bin/doir lsp` over the protocol.
  - Commits in proportion to the edit.
    On the million-line file (`tools/gen_scale.py`, 42 MB), Phase 2's first version took 721 ms per one-line edit against its 5 ms budget, and peaked at 1.3 GB.
    Profiled with `perf` on 2026-10-28, a steady-state edit spent 35% lexing, 9% parsing and hashing, 22% matching, 10% rewriting every entity's absolute location and 8% assigning order keys; copying the text cost under 1%, so mapping files into memory would not help.
    Phase 2 then took the fixes that live inside its commit (skipping unchanged declarations whole, locations on demand, no stored token array, an ASCII lexer fast path), which brought an edit to 242 ms median and the peak to 1.17 GB; profiled again, 84% of what remained was lexing and parsing the whole file, and matching was 1%.
    Leaving trivia out of the parser's tokens (6.6 million instead of 10.9 million), sizing their array from the measured density instead of over-reserving pages that were then zeroed, and lexing identifiers in one pass over an ASCII class table brought lexing from 26 to 13 ns per non-trivia token (300 to 570 MB/s) and an edit to 162 ms, about 140 ms of it the whole-file skim at roughly 21 ns per token.
    The rest of the work is not proportional to the edit until the edit stops relexing the file:
    - Text as a persistent rope per file (`fp.rope`), its versions immutable and sharing every leaf an edit leaves alone, so applying an edit and keeping the previous version for comparison cost O(log n), and line starts are maintained by the tree rather than rescanned.
      Files are copied into it rather than mapped, since copying was under 1% of an edit.
    - Per-block reparse (`doir.source.commitEdit`): an edit relexes and reparses only the innermost declaration whose braces enclose it and which a whole-file commit would still match to its entity (one record with a block and no error outside it, its hash unchanged or, if named, its name), retrying outwards and falling back to a whole-file commit when the edit crosses a block boundary or unbalances braces.
      Spans are relative to their parent, so an edit shifts only the spans after it along its path, and no records are kept between commits: the reparsed declaration is skimmed again from the rope.
      A one-line edit inside a block of the million-line file commits in 0.17 ms median (2026-10-29), against 160 ms committed whole; a randomized test checks every edit against a whole-file commit of the same text.
      Syntax errors are kept on the block holding them (`SyntaxErrors`), relative to its start, so a reparse replaces only that block's and an edit moves the rest with the spans; `reportSyntaxErrors` gathers a file's in source order, for the CLI once and for the LSP per publish.
    - Memory: the peak during a commit holds the whole file's tokens and records beside the store, which per-block reparse bounds by the edited block.
      On 2026-10-29 the million-line file's first commit peaked at 1.35 GB; profiled with massif, a quarter was libECRS's transaction journal, which recorded every component a first commit adds, a quarter the interned order keys, a fifth libECRS's per-entity index lists, and a ninth the tokens and records. libECRS now journals additions once per storage and restores the storage on rollback, and its index lists hold 32-bit slots; order keys share pooled chunks and 16-byte table entries; libfp's hashtable moves keys to make room as hopscotch hashing does, and fills to about 90% before growing instead of 12-25%; `addFile` registers the components most parsed entities hold first, since an index list runs to its highest component id; and `readFile` sizes its buffer from the file.
      Together they brought the peak to 536 MB, 12.6 times the text.
    - Chunked whole-file commits, to keep the tokens and records from ever covering the whole file: a block's contents, the file's root included, are cut into chunks of statements at the block's own level, found by a byte scan that tracks braces and parentheses and skips strings, characters and comments, and each chunk is skimmed on its own (`skim` at the block's depth).
      A cut is kept only if the chunk before it lexes with no unterminated token and parses with no error at its end, so a whole-file parse of the same text would have reached the cut between statements; otherwise the chunk grows to the next cut.
      A first pass gives each child's key and hash for matching and order keys, which need all of a block's children at once; a second skims each chunk again and builds it.
      A named block-valued declaration larger than a chunk is not skimmed whole: its header is parsed alone, its contents are chunked the same way one level down, and its hash, which covers its own tokens with each nested declaration a placeholder, is carried across those chunks.
      Errors are stored as before, a block's own gathered across its chunks.
      The randomized test compares chunked commits, with chunks made small, against unchunked ones.
      Chunks are skimmed ahead in batches on the engine's worker pool (`QueryEngine.workers`, a `bc-threads` pool, two pieces per worker), since a skim reads only its text; building stays serial, since the store, order keys and interned strings take no concurrent writers.
      On 12 threads that halves a one-line edit committed whole (186 to 91 ms wall-clock) and takes a first commit from 1.73 to 1.48 s, and the batch adds about 25 MB to the peak.
      With 256 KB chunks the million-line file's first commit peaks at 435 MB, 10.3 times the text, and a 100,000-line one at 9.9 times (2026-10-29); what remains is the store, chiefly libECRS's per-entity index lists, and the text held twice, once in the rope and once by `bin/doir` for printing.
      Two passes cost time: a one-line edit committed whole takes 178 ms against 148 ms in one pass, and a first commit about a fifth longer.
  - Parallel commits and queries.
    Profiled on 2026-10-29, with chunks skimmed on workers, the first commit of the million-line file spent about 89% of its time on the main thread: 36% interning order keys (21% of it FNV-1a over each key's digits a byte at a time), 20% parsing each declaration a second time to build it, 15% adding components, 7% interning strings.
    In order:
    - Order keys hashed a word at a time and their table sized from the records, before anything moves to another thread.
    - Building split in two: the parser turns a record into a plain description of what it writes (types, lookups, constants, parts, flags, annotation), which a worker produces right after skimming the piece, and the commit applies descriptions to the store on its thread.
      The second parse goes, and the parse half of building runs in parallel.
    - Concurrent interning: strings and order keys interned through tables split into shards, each behind a `bc.spinlock`, with append-only storage, so any thread may intern and readers never wait.
      Order keys of different parents never collide, since a key begins with its parent's digits.
    - libECRS bulk structure and parallel fill: `addEntities` hands out a contiguous run of ids and a bulk add gives many entities one component each, journaled once per storage as any addition is; workers then write the values of components that already exist, which the store already allows of distinct entities.
      The commit creates a piece's entities and slots on its thread and fills them on workers.
    - Where it stands (2026-10-29, best of five runs of `bin/doir bin/scale.doir` on 12 threads): the interning (`bc.interner`), hashing a word at a time with each shard's table indexing by bits the shard choice leaves alone, and describing on workers took the first commit from 1.58 s on one thread to 1.27 s. libECRS gained `addEntities`, `reserveConcurrentAdds` and `beginConcurrentWrites`: prepared storages hand out slots by an atomic counter, nothing another thread reads moves, the journal is the one lock, and a replaced component of an entity the transaction added is not journaled, since a rollback removes the entity whole.
      Rebuilds deferred to workers on it measured slower, 1.47 s: every piece prepares about twenty storages for its entities and trims what it did not use, workers contend for the interner shards that hold the common type names, and the commit's thread cannot keep matching while workers write, since the phase forbids its structural changes.
      So `doir.source` leaves them off (`deferBuilds`), tested; what would make them pay is preparing storages by what each description writes rather than for every entity, and a per-thread cache in front of interning.
    - Parallel queries: each check is a query per entity run in no order (`L-Sema`), so `doir.query.demandEach` runs a batch of independent demands on the engine's workers, each with its own stack of running queries and depth (thread-local), reporting their diagnostics in the order demanding them one after another would.
      Every query entity carries its value and a `Claim` component from the start, so bringing a query up to date writes only components that already exist, as libECRS's concurrent-write phase allows, which the batch runs in to assert that no worker changes the store's structure.
      A worker claims a query by setting its `Claim.owner` atomically; a demand from another worker waits until it is released, as rustc's `QueryLatch` does, and a wait that would close a loop through the queries other workers wait on is a cycle across threads.
      Whatever only the engine's thread may do is handed back to it: adding a query entity, writing a component (`produce`), creating an entity, and settling any cycle (`Q-Cycle`), so cycle reports and fallbacks are exactly those of one thread.
      A worker records the query entities it needed, which the engine's thread adds between rounds, so a first run reaches the workers a level deeper each round instead of falling back whole; what is still handed back after the last round runs on the engine's thread, in order.
      Diagnostics a worker brings up to date are withheld on the query and reported afterwards in the order one thread would have reached them.
      Queries are read without locks: the query tables are only read during a batch, and libECRS reads are safe beside writes to other entities.
      Created entities never come from a worker, so ids stay independent of scheduling.
      On the million-line file (2026-10-29, a 15 W 2+8-core laptop CPU, 12 threads) the checks' first run went from 364 ms on one thread to about 150 ms, and re-validating them from 48 ms to 21 ms; the workers' share levels off from 8 threads, where the efficiency cores and memory bandwidth limit it, and the rest is the serial walk collecting the blocks and the batch's own bookkeeping.
      ThreadSanitizer finds no race in the tests or in `--bench`, after two found in dependencies were fixed: libfp's dummy header for a null container was shared by every thread, and libECRS did not advance the generation of a storage written in place during concurrent writes.
    - Invalidation pushed along reverse edges, so re-validating after an edit costs in proportion to what the edit reached rather than to what was demanded.
      Salsa and rustc pull: a demand re-verifies a query by walking its dependencies, which for a file's checks is every block's checks and every entity they read.
      Here each entity lists the queries that read it (`ReadBy`), updated after each run from the difference between what it read and what it read before (on workers, recorded and applied afterwards, shared among the workers by entity).
      `doir.query.markChanged` marks the direct readers stale and queues them; before the next demand `settle` brings the queued queries that something reads up to date, and only one whose value changed marks its own readers in turn, so early cutoff stops the push where it stops a pull.
      A query that is not stale is then reused at once, unless a query below it holds diagnostics, which reusing it must report and so walks to; one nothing reads waits for its demand, as any query does.
      The checks are a system (`doir.checks.BlockChecks`) the engine runs as one memoized query per block (`doir.schedules.runSystem`): after an edit it visits only the memos a change marked stale, the blocks the commit added, and those holding diagnostics, batched on the workers.
      A refused allocation that loses an edge turns the shortcut off (`edgesMissing`).
      On 2026-10-30 (12 threads), re-checking after a one-line edit took 0.86 ms on a million-line file regenerated from today's `standard.doir`, from 23 ms, and 0.07 ms on 14 million lines, from 388 ms; the 42 MB file generated on 2026-10-28, whose copies carry 1,948 diagnostics, took 11 ms, the walk to those diagnostics, which re-verified every dependency of every query on the way.
      Each query now lists the queries below it that hold diagnostics (`ReportingReads`), in the order it read them, and reusing a current query walks only those, on the engine's thread and on workers alike; `doir.checks` collects for its batch only the blocks whose checks must run, leaving the reuse of the rest to report their diagnostics.
      That takes the 42 MB file's re-check to 1.4 ms (2026-10-30).
      Whether a query reports is not part of its value, so a query that starts or stops reporting while keeping its value marks its readers stale, which before let a reader be reused without ever reaching new diagnostics.
      The edges cost the first check (146 to about 380 ms on a million lines, 2.6 to 6.2 s on 14 million) and memory (14 million lines peaked at 20.2 GB, from 18.3 GB; a commit alone already peaks well over the ten-times budget at that size).
      So an engine may defer them (`edgesMissing` from the start): its queries record none and are re-verified by pulling, and `doir.query.buildDependents` builds every edge at once from what each query last read, counting each entity's edges first so its list is found and sized once, shared among the workers by entity.
      `doir --corpus` never builds them, since it never edits, and the server builds them once a file's first diagnostics are out and no message waits; it also rebuilds them after a refused allocation lost one.
      On the 42 MB file (2026-10-30, 12 threads) the first check went from about 330 to 225 ms, and the build, run while the server is idle, takes about 105 ms.
    - Whole-file requests stay in proportion to the file, as their answers are: on a million lines (2026-10-30) the server takes about 0.8 s for semantic tokens (52 MB of JSON), 1.7 s for document symbols (156 MB) and 0.1 s for folding ranges, a tenth of that at 100,000 lines.
      Converting offsets to positions was most of the symbols' time; positions now go through a cache of the last line converted and how far into it is counted (`doir.lsp.positions.LineCache`), which took symbols from 2.2 s.
      Semantic tokens by range, which an editor asks for what is in view, take 0.3 ms.
      `semanticTokens/full/delta` would shrink what is sent but keep about four bytes per token of the last answer per document, 100 MB at a million lines, so it waits for a file that needs it.
- **Order of work:** commits in proportion to the edit first (the rope, per-block reparse and syntax errors per block are done; memory, with chunked commits, is in progress), then the server's transport, JSON, lifecycle and position encodings, which need nothing from the commit work, then document sync and diagnostics, the first point at which both editors work, then the editor glue, semantic tokens and the store-backed features, with the ported `doir_check` checks feeding diagnostics as they land.
- **Verification:** A file with a deliberate syntax error still highlights, still lists its symbols, and still reports every other rule violation in it.
  The ported checks report the same violations as `doir_check` on the corpus.
  Typing inside one declaration re-runs the checks for that declaration and its dependents only.
  On the million-line file a one-line edit inside a block commits within Phase 2's 5 ms budget in a release build (`bin/doir --bench bin/scale.doir`), touching only the records and entities of the edited block, and the process peaks under ten times the text's size.
- **Deferred:** hover with deduced types, and references and rename, once deduction (`D-Deduce`), comptime evaluation and the `std.meta` entity queries exist (Phase 7).

### Phase 4: The Split
- **Goal:** Two packages where there is one, with no change in behaviour.
- **Deliverables:**
  - `core/`, the dub package `doir-core`, with its own `AGENTS.md`, `tests/runner.d`, `tools/lint.py` and `tools/doctest.py`; DOIR depends on it by path, as on Mizu.
  - The modules that hold no query state move to it as `doir.core.*`: the interned strings, the binding components and `Lookup*` (`doir.core.components.ast`, `types`), the builders, the lexer, the generated tables and the parser, and the components the parser writes (`SourceSpan`, `SourceAnnotation`, syntax errors and their fixes).
  - `doir.core.parse`: a one-shot whole-file parse, lexing, parsing and building with spans, with no rope, matching, order keys or `ChangedAt`.
  - Everything incremental stays: the query engine, the commit and its matching and chunking, positioned logs, imports, checks, schedules, the printer and formatter, the simulation and the language server.
  - The two packages share the root package `doir`, so neither has a `doir/package.d`, and each copy of `tools/lint.py` rejects an import from `doir.core` of any other `doir` module.
- **Verification:** Every test that passed before passes, the moved modules' tests run in the core's runner, `tools/gen_tables.py --check` passes against the core's tables, the parser differential, conformance corpus, simulation and language server harness pass unchanged, and the core builds for wasm32-wasi.
- **Where it stands (2026-11-17):** done.
  `core/tools/wasi.py` runs the core's tests on wasm32-wasip1 and wasip1-threads under Node; it links a 1 MiB stack, since wasm-ld's default 64 KiB overflows parsing `maxNesting` blocks (`IL-Nest`) in a debug build.
  The core is a `sourceLibrary`, as libECRS is, since a static library would carry a second copy of libECRS into DOIR's link.
  A test in `doir.source` checks that `doir.core.parse` builds the same declarations as the incremental commit over the corpus.
  On a million-line file in a release build, the one-shot parse takes 516 ms and peaks at 342 MB, against 1.22 s and 448 MB for DOIR's first commit on one thread (871 ms and 515 MB on 12); DOIR's pays for the bookkeeping that lets an edit commit in 0.2 ms.

### Phase 5: Core Semantics
- **Goal:** The semantics of Part II, minus the full profile's tower, run once in lexical order over the builders' IR.
- **Deliverables:**
  - Resolution: each `Lookup*` component replaced by the entity-valued one it names (`R-Unqual`, `R-Order`, `A-Res`, `R-Merge`, `R-Shadow`), a forward reference evaluating its declaration on demand.
  - Deduction (`D-Deduce`, `D-Assert`), structural identity (`S-Struct`), layout (`S-Field`), former memoization (`TF-Memo`), and modifiers over positioned effect logs folded at each read and frozen at the end (`M-Flag`, `M-Freeze`, `C-Order`, `L-Freeze`).
    The positioned logs and order keys move here from DOIR, which keeps only the query that owns each entry.
  - A stack of declarations being evaluated, which reports a cycle with its chain (`Q-Cycle`), and every limit of `IL-Limit` named and asserted.
  - Each entry point works on one declaration and takes an optional read log, null when the core runs alone (Principle 10).
  - The `P-Core` diagnostics: each call the core profile rejects, annotated, with a hint naming the full compiler.
  - The bootstrap (`H-Boot`) folded as it is reached: `compiler.base_type`, `pointer` and the other level-0 builtins Phase 6 and Phase 7 call, with constant arguments, in lexical order (`C-Order`).
  - The `HostServices` table (`H-Services`, `H-ABI`), versioned and looked up by name, so Mizu (Phase 7) and the JIT (Phase 10) share its layout and every hook has one implementation.
  - Comptime without a host: a call of an always-comptime hook with constant arguments calls its `HostServices` entry, and a call of an always-inline wrapper whose body is straight-line, declarations and calls with no `B-If`, `B-Loop` or label, is inlined (`C-Inline`) and folded the same way.
    A case that must run any other body waits for a comptime host, Mizu in Phase 7, and is pending until then; the core gains no host of its own here.
  - A check driver, `core/bin/doir-core` (the `check` configuration, test tooling rather than library API), which parses `reference/compiler.doir` as the builtin block, the machine it runs on as DOIR text the core supplies (`doir.core.machine`, `T-Intrinsic` layouts, no code generation) and `standard.doir`, pastes what they paste (`I-Paste`), then evaluates the case in lexical order and the prelude where the case reaches into it (cached on disk as a serialized module in Phase 11).
    It exits 0 on accept, 1 on reject, and 3 when the case needs a comptime host, which `tests/conformance.py` counts as pending.
  - The corpus says which profile each case is for (`P-Core`): the tags of the tower, targets and output (`L-Tower`, `L-Scan`, `L-Lower`, `L-Sema`, `L-Bind`, `T-Value`, `T-Split`, `T-Bridge`, `O-*`, `OS-Target`) are the full profile's, and so is every `backends…` case, whatever its tag; every other case is the core's, and a `// profile: core` or `// profile: full` line overrides either.
    `tests/conformance.py --profile core` runs the core's cases.
  - The comptime bodies of the machine primitives (`C-Interpret`): arithmetic, comparisons, conversions and memory operations as native D functions with the semantics of §13 and §14 at the target's widths (`H-Target`), which Phase 7's Mizu host calls and Phase 10 binds as `std`'s.
- **Where it stands (2026-11-18):** done.
  `core/bin/doir-core` decides 73 of the corpus's core cases, every one as the corpus says, and leaves 83 pending, nearly all for a comptime host or code generation: a body with runtime control flow, a call that runs a function's body at runtime, or a hook no table entry implements, such as attributes, overloads and source locations.
  Beyond the scope above, a `std.if` whose condition is a comptime value splices the block it picks (`C-Splice`), since `std`'s kind wrappers choose their family that way, and any straight-line body folds, not only an always-inline one, since `std` marks its wrappers always-inline with a call only folding can run.
  The driver evaluates the levels below the program first (`L-Stage`), so each case evaluates all of `std`, about a tenth of a second.
- **Verification:** The conformance corpus's core cases that need no comptime host pass in the core (`tests/conformance.py --checker core/bin/doir-core --profile core`), with every annotation and hint, and the rest are listed as pending; a seeded test compares the core's answers with and without read logs, and with declarations evaluated in a random demand order, against lexical order; the primitives' answers match `tests/software_float.py`'s model and the spec's integer rules on seeded operands at every width.

### Phase 6: Level 0 (`compiler`) & Emission Base
- **Goal:** Query-driven byte emission of lowest-level binding primitives.
  This phase and every one after it build DOIR, in the full profile (`P-Full`); the core profile rejects the output builtins (`P-Core`).
  The primitive types `base_type` and `pointer` build are the core's (Phase 5), and the queries here call it per declaration.
- **Reference:** `source/doir/pipeline/opt/byte_emiter.d` in `tree/D`.
- **Deliverables:**
  - Queries: `type_of(EntityId)` and `emit_object(Target)`, one artifact per target.
    A build with no target gets the default one (`T-Value`), but no backend exists to supply it until Phase 7, so here the default lowers nothing and its artifact is the bytes comptime emitted.
    `lower_level` waits for Phase 7.
  - Output sections (`O-Section`): `compiler.section` and `compiler.sections.make`, and `compiler.emit_artifact`, which writes a section to a path under the output directory once the build succeeds, as many files as the build makes (`O-Artifact`).
    `compiler.emit`, `emit_bytes`, `emit_bits` and `reserve` append to a section, bit by bit in the order `compiler.assembler.bit_order` declares (`O-Bits`), and `position` and `patch` work within the current contribution (`O-Fixup`).
    These are bootstrap builtins the compiler runs itself, not host hooks (`H-Boot`, `H-Hook`), so the `HostServices` table waits for Phase 7.
  - `format.flat.doir`, the format with no header (`O-Format`), so the first backend writes an image with no ELF to get right first.
  - The `compiler` namespace at its minimum (`H-Boot`): primitive type creation (`base_type`, and `pointer`, which builds `compiler.byte_pointer`) and byte emission only.
    Every other builtin-block name waits until a level-1 runner exists.
- **Verification:** Compile `test_string.doir`, which emits into a section and writes it to `res.bin` itself with `compiler.emit_artifact`.
  A ModRM byte written as fields of 2, 3 and 3 bits most significant first equals the byte written whole, and a 32-bit word written least significant first equals its little-endian bytes; each `O-Section`, `O-Bits`, `O-Fixup` and `O-Artifact` reject case fails with its annotation and hint, and a failed build writes no file.
  The build makes no target and there is no backend yet to supply the default, so nothing runs the root as a script (`L-Entry`): every line folds, and the root needs no terminator until Phase 7.
- **Where it stands (2026-12-07):** done.
  `bin/doir file.doir` (then `-o directory`) builds `test_string.doir` into an 11-byte `res.bin` holding `Hello World`.
  DOIRcore evaluates under a profile (`P-Core`, `P-Full`): under the full one it rejects no call, and folds a bodyless `compiler` builtin through `Evaluation.builtinHook`, which DOIR fills with `doir.emission.fold`.
  `doir.build` runs one build: the builtin block (`reference/compiler.doir`, built into the executable) and the program, evaluated once in lexical order in a store of the build's own.
  Its `typeOf` and `artifactsOf` are `type_of` and `emit_object` of the default target; memoizing them over DOIR's store, with the core's read log as `Reads`, is Phase 7's.
  Each file named is its own build, and the files are written only once every build succeeds; one that cannot be written removes those written before it.
  A program that names `std` is left pending with a warning, since `std` loads over a target's level from Phase 7, and so are the builtins a writer reads after placement, relocations and the tower.
  `tests/conformance.py --checker "bin/doir --corpus --build" --profile full` decides 16 of the full profile's cases, every one as the corpus says, the `O-Section`, `O-Bits`, `O-Fixup` and `O-Artifact` ones among them, and leaves 30 pending for the tower, targets and `std`; `tools/test_all.py` runs it.
  Two core fixes came with it: a pointer the core constructs and a function type's parameter, each evaluated on demand, were left pending rather than answered.

### Phase 7: Comptime Host ABI & Level 1 (`mizu`)
- **Goal:** Implement two-level ascent/descent and VM comptime execution via the host ABI.
- **Reference:** `source/doir/pipeline/opt/mizu/comptime_evaluate.d` and `mizu/instructions.d` in `tree/D`; `rustc_const_eval/src/interpret` (`InterpCx<M: Machine>`, abstract memory) in rustc for the host-services split.
- **Deliverables:**
  - `mizu.doir` and `standard.mizu.doir` ported from `tree/D` (not yet in this repository): the mizu backend this phase runs, imported into a backend namespace, made a target and lowered onto `compiler.levels.builtin` as `reference/backends.doir` does, and what `test.doir` and `test_call.doir` include.
    `reference/machine.doir` states what the port has to satisfy.
  - The `compiler` names a backend needs before level 1 can run (`H-Boot`): `compiler.signed_base_type`, `float_base_type`, `comptime_base_type`, the modifiers `never_comptime` and `always_inline`, the encoder helpers `shift_right` and `truncate_to_byte`, `indicate_return`, `return`, `block_result`, the `compiler.level` type and `levels.make`, `this_file`, `lower_to`, `check`, `set_host` and `builtin`, and `compiler.paste_file`, which the backends file pastes `machine.doir` in with (`I-Paste`).
    These are what the Mizu port and its backends file call; each system in the port's `run_schedule` calls becomes a `compiler.levels.check` on the target whose entities it analyses (`L-Sema`), and its `override_fallback_schedule` becomes the passes of the Mizu edges, onto `builtin` and from `std`, which both run the legacy schedule as it stands.
  - The tower scan (`L-Scan`, `L-Tower`): before ascent, read every `make`, `this_file` and `lower_to` call, resolve their arguments by name across the build's files, add the implicit edges (`L-Lower`), reject cycles, and rank the levels.
    This phase needs only the conventional tower, one target under `std` and the program; Phase 14 exercises the rest.
  - The `HostServices` table and the comptime bodies of the machine primitives are the core's (Phase 5, `C-Interpret`); this phase points DOIR's comptime at them.
  - The `std.meta.*` prototypes of `standard.doir` bound to that table (`H-Boot`), so comptime code stops reaching into `compiler`.
  - Mizu as the comptime host, its hook instructions dispatching through the core's `HostServices` (`H-Hook`); the JIT joins it as the second host in Phase 10, sharing every hook's implementation, and `H-Det` compares them.
    The core's check driver runs bodies on it too, so the core cases Phase 5 left pending for want of a comptime host pass.
  - Deduction (`D-Deduce`, `D-Assert`) and in-place modifiers (`M-Flag`, `M-Freeze`) are the core's (Phase 5); DOIR memoizes them as queries per declaration, recording the core's read log as `Reads`, and owns each effect-log entry by the evaluation that wrote it.
    `standard.doir` loaded from source, as the full profile allows, needs them: its first lines apply modifiers, and `std.meta.entity_of` has a deduced parameter.
  - Ascent query `evaluate_comptime(EntityId, Position)`, wrapping the core's evaluation of one declaration, keyed by ⟨entity, lexical position⟩ inside a level and by entity alone once it is frozen (`L-Freeze`, `M-Lexical`).
    Each evaluation runs under a time limit and a memory budget at or above the minimums `IL-Steps` and `IL-Memory` set, the time guessed from the program's size or given with `--comptime-timeout` and read on Mizu's side only at labels, so its dispatch loop stays fast; running out is an `IL-Steps` or `IL-Memory` diagnostic at the call that started the evaluation, never a hang.
    Deduction peels constructors to the `IL-Deduce` depth, and a pack's size is bounded by `IL-Pack`.
  - Level freeze transition `freeze_level(Level)`: an engine state change and an input commit, not a memoized query, that makes cross-level queries defined (`L-Freeze`).
    An edit to a frozen level marks it and every level above it unfrozen, a per-level flag that walks no dependency edge; re-freezing writes the folded components as inputs and sets `ChangedAt` only where a folded value changed, so early cutoff reaches across levels.
  - Lowering query `lower_level(EntityId, Level, Target)` from level 1 to 0.
    The lowering query for τ adds τ to the `Lowered` relation of each entity it retires and lists that entry, not the whole component, in its `Outputs`, so an edit that re-runs one target's lowering clears only that target's entry.
  - Passes and descent as schedules (`L-Lower`): a `lower_to` edge's pipeline is an `ecrs.schedules.sequential` over its pass list, built from the tower the scan read, each pass a schedule over the engine (`doir.schedules`), and descent runs the levels' pipelines top-down in the same way.
    The ordered pipeline the spec gives passes is what `sequential` already is, so the passes need no runner of their own.
  - Passes as systems over the store.
    A pass that rewrites each entity of a node kind on its own is `ecrs.schedules.sequential!pass` or `parallel!pass` over the owners of that kind's tag, inside `concurrentWrites` when it writes; `sequential!fn(owner)` visits every live entity, so libECRS gains a system restricted to the owners of a component set rather than each pass filtering for itself.
    A pass that iterates to a fixed point, such as folding and dead-code removal feeding each other, is `ecrs.schedules.untilStable` over them, watching the components they rewrite; a mutable access counts as a change, so such passes read through a `const` context.
    Reuse across edits is `doir.schedules.whenChangedAt`: an edge's pipeline, and each unit emission is split into, runs only when a query entity it lowers from changed since it last ran, with early cutoff, as rustc reuses codegen units.
    Never `ecrs.schedules.whenChanged` for this: it watches a component type's generation store-wide, so any edit anywhere re-runs everything.
    Ascent stays demand-driven: checks are queries per entity (`L-Sema`) and comptime is `evaluate_comptime`, and schedules only drive them (`doir.schedules.demanding`), so Phase 19 compares queries against scheduled passes rather than schedules against schedules (H2, H3).
  - Commits of a build's files.
    From here a build has several files (the Mizu port, `standard.doir`, the program), and `bin/doir` commits each as `sequential(committing, checking)`.
    Skimming reads only a file's text, so the commit splits into a skim of every file at once, `ecrs.schedules.parallel` over the files, then each file's matching and store writes in turn; the writes stay serial because a commit changes the store's structure outside the engine's exclusive section.
  - The `L-Erase` read barrier as a dependency-graph check (`rustc-architecture.md` D6): a query below level n for target τ that records a read of an entity whose `Lowered` relation holds τ is reported as a compiler bug.
    Phase 17 extends it to the full `T-Legal` verifier.
  - The comptime-aware LSP features Phase 3 deferred: hover with deduced types, and references and rename over the `std.meta` entity queries.
    Hover at a position reads the comptime state at that position (`L-Freeze`).
- **Where it stands (2026-12-10):** 7a, the tower, done; 7b, the incremental bridge, done (freezing each level inside `doir.build` waits for Phase 9's query-owned emission); 7c, the Mizu backend, rebuilt rather than ported, done to the extent below; 7d, Mizu as the comptime host, done (including `HostServices` hook callbacks via `doir.comptime_hooks`, with a time limit in place of a step count); 7e, the comptime-aware LSP, done within one document over the server's shared incremental store.
  What Phase 7 leaves to later phases is listed at the end of this entry.
  A build is now the builtin block, the backends file (`reference/backends.doir`, a `backends…` case, or the one a `// backends:` line names), `standard.doir` and the file it is for, in one store.
  `doir.tower` reads the tower from them before anything is evaluated (`L-Scan`): every `make`, `this_file`, `lower_to`, `check`, `bind_pass` and `set_host` at level scope, its arguments resolved by name across the files, then the implicit edges, cycles, ranks, two ways down, `L-Mono`, the host, and each target `std` sits over checked against `sig(std)` (`T-Sig`) and for a second pasted operating system or format (`OS-Target`).
  A build with no target gets the default backend, the prototype machine freestanding with the flat format, read as `reference/default_backend.doir` (`T-Value`).
  The scan binds each tower call's callee and arguments as it resolved them, so a backends file names `std.level` though `std` is above it, and the levels are added to DOIRcore highest-ranked first, each seeing only the levels beneath it (`Evaluation.setBelow`).
  The levels are evaluated the lowest first and the file the build is for last; what another file leaves pending is not the build's.
  `tests/conformance.py --checker "bin/doir --corpus --build" --profile full` decides 38 of the full profile's 48 cases (36 of 46 before 7d), every one as the corpus says, and leaves 10 pending: bundles (Phase 14), a C library's `load_library` and the bridges (Phases 9 and 14), `T-Live` and a bound function's body, which wait for a comptime host.
  7b so far: `doir.semantics.Evaluate` runs DOIRcore on one declaration per query over the engine's store, with a state of its own; the core's read log becomes its `Reads`, every component the core writes its `Outputs` (`Evaluation.writes`), each effect-log entry is owned by it (`Evaluation.logOwner`), the entities the core makes are the query's (`Evaluation.createHook`), the core's demand of another declaration is that declaration's query (`Evaluation.demandHook`), and the core's diagnostics are the query's; `typeOf` and `comptimeValue` are `type_of` and `evaluate_comptime`.
  A seeded test edits a library and a program and checks every answer and diagnostic against a cold build, and an edit of a machine constant re-runs only the evaluations that read it; a commit that changes a block's entries now drops its name index.
  `doir.semantics.freezeLevel` is `freeze_level`: an input commit that starts a revision and folds a level's logs (`doir.effects.freezeLevel`), marking an entity changed only where a folded value differs, and `unfreeze` clears the flag of an edited level and of every level that sees it.
  A build now runs through the engine: `doir.build.Build` owns a query engine over its store, the core's evaluation is the one its `Semantics` drives, each declaration is an `Evaluate` query demanded in the levels' order, and what the queries report is gathered back into the build's diagnostics; a pending evaluation names the call it waits at (`Evaluated.at`).
  Conformance is unchanged; indexing the tower scan's names by level paid for the engine's overhead (1.47 s per build of `test_string.doir` in a debug build, against 1.37 s for one cold evaluation).
  `doir.source.commitFiles` skims a batch of files in parallel on `engine.workers` and writes them serially in one transaction, `doir.build` commits its files through `doir.source` (`openCommitted` and `openSharedBase` reuse an existing store), `bin/doir` shares its committed store with single-file and `--corpus --build` builds, and deleting a declaration evicts its `Evaluate` query and strips its shared-log effects; freezing each level inside `doir.build.evaluate` still waits for Phase 9's query-owned `emit_function`, since a re-run after a freeze would emit twice.
  Core fixes that came with it: a namespace nested in merged namespaces merges too (`R-Merge`), a namespace passed as a value is of type `namespace` and folds to its entity, `compiler.levels.builtin` folds to the builtin block, a use of an absent optional machine feature is a `T-Optional` error, and values spread into a trailing pack are pending rather than mistyped (`F-Pack`), which moves three core cases that were rejected for the wrong rule to pending (70 decided, 86 pending).
  7c's first slice: `mizu.doir` is the Mizu backend, written to `reference/machine.doir` with Mizu's registers and bit order, and every primitive still bodyless; `mizu.instructions.doir` is Mizu's instruction ids and table hash, generated from `mizu.lookup.defaultLookup` by `tools/gen_mizu.d` and checked by `tools/test_all.py`; `format.mizu.doir` writes Mizu's portable binary (header, opcodes, terminator, stack data) through `compiler.sections.copy`, which `doir.emission` now folds.
  `reference/backends.doir` and the default backend pair Mizu with the freestanding operating system and that format, so `O-Bits.modrm-as-fields` names a backend whose machine declares no bit order.
  `tests/mizu_run.py` builds each program in `tests/mizu/` and runs its binary on MizuRunner; `tests/mizu/opcodes.doir` writes three opcodes by hand and prints 40.
  7c's second slice: a program's own runtime lines become Mizu opcodes.
  DOIRcore marks a typed line of the program's root that does not fold `Runtime` when its callee is never comptime or an argument is runtime (`C-Call`, `L-Entry`, `Evaluation.program`), where it left it pending, and a never-comptime callee no longer folds at the top level.
  `doir.lowering` then lowers each `Runtime` line in lexical order: a `std` prototype runs the host backend's body at the same path (`I-Extern`), a backend's own function runs as itself, each through `doir.core.folding.runBody` with constants bound to their values and runtime values to their bindings, and `compiler.assembler.register_for`, `return_register` and `indicate_return` fold to the registers it gave out, one per runtime value from the machine's classes in declared order (`REG-Phys`, naive until Phase 9; pinning and sharing are pending).
  Once a line is lowered, the host's `compiler_impl.write_object` writes the binary.
  `mizu.doir` has its encoders (`mizu.emit_opcode`, `emit_immediate`), `mizu.debug_print`, and bodies for `comptime_to_runtime`, `halt` and every integer operation Mizu has one instruction for; `compiler.emit_bits` takes any integer of at most 64 bits, so encoders write registers as they are, `register_for` has the spec's `(T: type, value: T)` signature, and `shift_right` and `truncate_to_byte` fold.
  Mizu's integer instructions are 64-bit and unsigned, so these bodies are exact only for unsigned 64-bit operands and `u1` until conversions are lowered; `max`, `min`, the overflow tests and the sign tests stay emulated, which lowering does not reach yet, so a line calling one leaves the build pending.
  `tests/mizu/add.doir` prints 6 and `tests/mizu/integers.doir` checks fifteen operations on MizuRunner; conformance is unchanged.
  `Lowered` (`L-Erase`) is not recorded yet: lowering runs outside the query engine, as emission does, until slice 6 makes the passes schedules.
  7c's third slice: control flow.
  `doir.lowering` became a walker: a runtime line inlines its callee's body, whose lines it walks in order, folding a comptime one through the core with its arguments' values (`doir.core.folding.foldCallWith`, a builtin receiving a runtime argument's binding, `C-Valid`) and inlining a runtime one in turn; `std.run_block` and a comptime `std.if` splice a block (`C-Splice`), `std.block_result` and `std.return` hand a value back to the calling line, and a machine's body for a std primitive never folds (`C-Interpret`).
  Registers are given out when a body asks for `return_register`, so a line whose body hands a value back takes that value's register.
  Labels are numbered per placement, every label of a block before its first line, so a jump names a later one (`B-Label`, `WF-Order`); `compiler.assembler.placed_label` and `label_number` give the numbers to a machine that marks labels in its code, as Mizu does with `label` and finds them with `find_label`.
  `mizu.doir` has `place_label`, `jump_to`, `jump_to_if`, and `if` and `while` for blocks that hand back nothing; DOIRcore treats a block declaration as decided, and lowers the program's `if`, `while`, `for` and block terminators.
  `tests/mizu/branches.doir` checks a runtime and a comptime `if`, a forward jump, a loop left by a jump and a loop never entered.
  A block handing a value back through `if`, and a loop counting in memory, wait for memory (slice 5).
  7c's fourth slice: calls.
  A function the program or a library declares, not always-inline and with nothing deduced, survives inlining (`C-Inline`): each call runs the host's `compiler_impl.call`, which `pass_arguments` (recursive, its slot computed at comptime through `compiler.argument_count` and `argument`) fills, and the function is queued and emitted once after the program's lines: its entry label, `prologue`, its parameters copied out of the argument registers with the host's `std.copy`, its body, where its own `std.return` is `emit_return`, and an `epilogue` if it runs off its end.
  Mizu saves the return address in a register of the function's own (registers are not reused until Phase 9), passes arguments in `a0`… and returns in `a0`, and tears down at each return; the naive allocator never gives out the argument registers.
  A function that reaches itself through calls leaves the build pending until Phase 9 saves registers, and a return inside a runtime branch of an inlined function is pending until inlining builds a join.
  DOIRcore decides a function definition by resolution and leaves a line of a function body to be run per call (`isPerCall`), and a host hook now runs a std primitive even where a machine gives it a body (`C-Interpret`), so Mizu's integer bodies fold at comptime with the host's semantics; `mizu.doir`'s emitting primitives carry `std`'s `never_comptime`, and its encoders take any integer for each field.
  `tests/mizu/calls.doir` checks calls, a call inside a called function, and returns from a runtime branch.
  7c's fifth slice: memory, floats and conversions.
  `mizu.doir` gives bodies to `std.pointers.*` and `std.stack.*` over Mizu's pointer and stack instructions, to every `std.float` operation but `remainder` over its binary32 and binary64 instructions, to `square_root`, `is_infinite` and `is_not_a_number`, to `numbers.widen`, `truncate` and `float_convert`, and to `for`; a body picks the instruction by its operands' width, sign and kind through the host's type queries, which the backend's own `std.meta` declares, and folding helpers (`mizu.by_width`, `by_sign`); a narrow unsigned result is wrapped through a stack slot, since a narrow store hands back its value zero-extended, and a comparison, division or right shift of a signed type uses Mizu's signed instruction.
  Lowering deduces a parameter that only the return type names from the line's declared type (`D-Return`), and DOIRcore gives a number a hook hands back untyped the type its destination declares, which decides seven more core cases (77 decided, 79 pending), each as the corpus says; `compiler.emit_bits` writes a float's bits.
  `tests/mizu/memory.doir` counts down through a stack cell in a `while` and up in a `for`, and stores a truncated byte; `tests/mizu/floats.doir` checks float arithmetic, comparison and conversions; `tests/mizu/integers.doir` adds signed comparison and division and a wrapping byte.
  Signed values narrower than 64 bits are not sign-extended, `std.stack.push` ignores its alignment, and `if` cannot hand a value back yet; Mizu's extensions stay `mizu.debug_print` rather than a `standard.mizu.doir`.
  7c's sixth slice: passes and retirement.
  Lowering runs the passes the host's edge onto builtin names (`L-Lower`), parsed from its list, `sequential(...)` or one name, in its order: `inline_functions` lowers the program's lines and `lower_functions` emits what survives inlining, while `assign_registers`, `materialize_immediates` and `materialize_labels`, done as the machine's bodies run, check what those left; an unknown name is an error at the edge, and an implicit edge, as the default backend's, runs them all.
  It runs as the query `doir.build.LowerProgram`, which retires every declaration of the program for the host target (`Lowered`, `L-Erase`) and then checks the read barrier on the engine's dependency graph: no declaration's evaluation beneath the program read one of the program's.
  Not done: the passes as `ecrs.schedules` systems over a component set, and `untilStable` and `whenChangedAt` over them, which need lowering split into passes that rewrite entities rather than one walk that emits as it goes (Phase 9, with `emit_function`, owns emission).
  7c is done as far as Mizu runs programs; Phase 9 replaces its naive registers and makes emission query-owned.
  7d: Mizu is the comptime host.
  A call whose body DOIRcore cannot fold, a loop or a branch that returns, goes to `Evaluation.comptimeHook`, which DOIR fills with `doir.comptime`: the lowering walker compiles the call in comptime mode, where a constant meeting runtime code is loaded into a register (`C-Interpret`), each argument loaded, the call, a halt and every function it calls; the code is cut back out of the host's sections (`doir.emission.rewind`), run in-process on Mizu, and its value read from its register.
  A call the walker cannot compile yet stays pending with its diagnostics dropped, so the host never rejects what a fuller one would run; a call handing back anything but a number of at most 64 bits, such as a pointer or an entity, is pending too.
  Each run has a time limit, not a step count: Mizu's `label` reads the clock once every 1024 labels and traps past `RegistersAndStack.deadline` (`mizu.opcode.pastDeadline`), which every loop and call of DOIR's code passes through, so no instruction was added and MizuRunner still loads DOIR's binaries.
  The limit is five seconds and one more per 64 KiB of the program, which `IL-Steps`' minimum of 2^24 steps (about 1.5 s of a loop here) fits under, or `--comptime-timeout <seconds>`; running past it is `IL-Steps` at the call, running out of Mizu's stack `IL-Memory`, and a division by zero `UB`.
  DOIR's debug and unittest builds are now optimized, as MizuRunner's are, since Mizu's dispatch needs tail calls (a check took 1.35 s before and 0.4 s after).
  `C-Interpret.program-loop-runs-at-comptime` and `IL-Steps.loop-never-ends` are new full-profile cases; the core profile's cases run through `bin/doir` too (`tools/test_all.py`'s "core conformance on Mizu"), deciding 94 and leaving 62 pending, against `core/bin/doir-core`'s 77 and 79, every one as the corpus says.
  `B-Loop.program-yields-to-heap` passed a literal to `std.add` in an emitted body, which `WF-ToRuntime` rejects, so it converts its constants now, and lowering reports such a constant as `WF-ToRuntime` at the program's line rather than `REG-Phys` inside the machine.
  Mizu calls back into `HostServices` (`H-Hook`) through the comptime-only extension instruction `doir.comptime_hooks.hostCall` (`mizu.lookup.Lookup!(doir.comptime_hooks)`, keeping `mizu.lookup.defaultLookup.tableHash` and runtime `.mizu` binaries unchanged), marshaling dynamic scalar and entity operands and preserving hook diagnostics (`DG-Assert`, `N-Undefined`, `M-Flag`, `M-Freeze`); side-effecting hooks inside runtime branches defer to Mizu execution so untaken branches never fail eagerly, and Mizu comptime calls may hand back 1..64-bit numbers or `type`/`std.meta.entity` handles.
  The core's own check driver gains no host, since lowering is DOIR's and the core cannot depend on it; most of what it leaves pending is a `std` wrapper over a hook the core does not implement yet (overload sets, symbol names, attributes), which no host decides.
  `IL-Memory` is Mizu's fixed stack; there is no comptime heap to count yet.
  7e: the comptime-aware LSP.
  Hover builds the document as a program (`doir.lsp.semantics`, from the `standard.doir` beside `bin/doir`) and adds the declaration's type as the core evaluated it, deduced ones included, a type's modifiers as they are at the hovered line (`L-Freeze`), and a comptime value.
  `textDocument/references`, `prepareRename` and `rename` reach every name resolving to the declaration, a name passed to `std.meta.entity_of` included, within the document; a new name must be one identifier.
  `tests/lsp_test.py` hovers a type above and below `never_comptime`, a `_` type and a constant, and renames through `std.meta.entity_of`.
  Hover evaluates the open document incrementally on the server's shared store through `doir.lsp.semantics.Workspace` (committing builtin, default backends, and `standard.doir` once and re-running only evaluations an edit reached, falling back to a standalone build for files with custom `backends:`, `paste_file`, or tower calls); references and rename stay in one document until the server resolves imports.
- **Verification:** `standard.doir` loads over the mizu level; fold compile-time expressions; a comptime loop that never ends, and one that allocates without freeing, each stop with their `IL-` diagnostic, and accept cases at each limit's minimum compile (`IL-Limit`); after lowering, every Level 1 entity's `Lowered` relation holds the target, still answers queries, and is read by no level-0 rewrite or emission; editing a machine-level constant re-runs only the `std` queries that read it; hovering a type on a line above a modifier applied to it shows the type unmodified.

### Phase 8: Core Lowering and the Native Backend
- **Goal:** Native code, fast to produce, for the machine the core runs on.
- **Deliverables:**
  - A compact linear IR built from resolved entities, one function at a time, with blocks, block results and calls (§7, §9).
  - A linear-scan register allocator keeping `REG-Virt`, `REG-Share` and `REG-Phys`, which DOIR's backends later reach through `compiler.assembler.*` (Phase 9).
  - An x86-64 encoder writing into executable memory; executable pages and the instruction-cache flush are libfp's, since only libfp calls the operating system.
  - Jitted code reaching the host through Phase 5's `HostServices` table as direct calls (`H-Hook`).
  - The JIT API: compile every declaration, or compile one function with a stub in front of each callee that compiles it on its first call (`L-Embed`); find a compiled function by name; free.
  - A Mizu lowering beside the native one, for machines with no encoder and for wasm.
- **Verification:** A corpus of core-profile programs over the builtin block's types (calls, blocks, loops, memory) compiles and runs natively and on Mizu with the same results; a seeded test calls random functions of a generated file in random order and checks each result against Mizu's; JIT time per function is measured and a budget set from it.
- **Status:** Done.
  Executable page-backed memory lives directly in `libfp` (`fp.pointer` `PointerType.dynarrayWritable`/`dynarrayExecutable` header tags and `fp.dynarray` `createExecutable`, `sealExecutable`, `unsealExecutable`, `flushInstructionCache`, strictly W^X via `mmap`/`mprotect` on POSIX and `VirtualAlloc`/`VirtualProtect` on Windows), and `libECRS` exposes `ecrs.registry.registryHandle`/`attachRegistry` so dynamically loaded shared-library plugins share one host component registry.
  `doir.core.lowering` lowers one function or deduced specialization at a time into a detached standard-DOIR `ast.Block` in the `libECRS` store without mutating structured source, flattening `std.if`/`std.while`/`std.for`/block results onto `place_label`/`jump_to`/`jump_to_if` + `copy` + `compiler.assembler.share_register` (`REG-Share`) for scalars and stack cells for aggregates; `LoweredFrom` records provenance unless `compiler.disable_lowering_provenance()` is called, which skips provenance and releases detached lowered entities immediately after encoding.
  `doir.core.regalloc` provides a target-parameterized (`RegisterProfile`) linear-scan register allocator implementing `REG-Virt`, union-find `REG-Share`, loop-extended live intervals (using `LoweredFrom.role` or backward jump-target fallback), and `REG-Phys` via shared per-target `VirtualReg`/`PhysicalReg` components (`doir.core.components.lowering`), ready for Phase 9's `compiler.assembler.*`.
  `doir.core.jit` defines the pure C-ABI `JitBackendPlugin` vtable (`doir_jit_backend_v1`), dynamic plugin loader (`fp.io.library`), and `L-Embed` `Jit` API (`create`, `registerBackend`, `loadBackendPlugin`, `selectBackend`, `compileAll`, `compileFunction`, `find`, `call`, `free`), attaching `JitCompiled` (`Relates!"lowered"`, `backendName`, `entry`, `slot`, `codeSize`, `lazyStub`) directly to compiled function entities; `doir-core` itself ships zero built-in backends and has no `mizu` dependency.
  Two dub subpackage plugins live under `core/backends/`: `doir-core:x64` (`doir.core.backends.x64`, native x86-64 encoder parameterized over System V AMD64 and Win64, strictly W^X GOT lazy compilation stubs, and direct C-ABI invoker/assertion hooks) and `doir-core:mizu` (`doir.core.backends.mizu`, portable in-process Mizu bytecode backend with `CoreLookup = mizu.lookup.Lookup!(doir.core.backends.mizu)` leaving `defaultLookup` untouched); both build as static libraries, dynamic shared libraries (`--config=dynamic`), and on `wasm32-wasi` (single-threaded and threaded).
  Full `DOIR` supplies the built-in direct flat-DOIR fallback plugin `doir.jit_fallback` (`"doir-fallback"`, `createDefaultJit` registering `x64` -> `mizu` -> `doir-fallback`), verified by a 3-way differential corpus (`sum_for`, `struct_ops`, `signed_ovf`, `float_math`, `eight_args`), a seeded 16-function random-order lazy-compilation test (`H-Det`, `L-Embed`), and dynamic `.so` plugin loading of both `libdoir-jit-x64` and `libdoir-jit-mizu`.
  Measured compile speed over 64 generated functions (`-O`): `x64` 409.4 us/fn (26.2 ms), `mizu` 407.4 us/fn (26.1 ms), `doir-fallback` 334.1 us/fn (21.4 ms); Phase 8 sets a CI budget of 5 ms/fn (enforced across the 3-way 16-function differential run at 500 ms total).

### Phase 9: Internal Virtual & Physical Register Allocation
- **Goal:** Manage internal virtual registers (temporaries), support explicit virtual register aliasing, and map virtual registers to physical registers.
- **Reference:** `opt/assign_temporaries.d` and `opt/lower_functions.d` in `tree/D`.
- **Deliverables:**
  - Virtual register assignment query (`REG-Virt`) and register sharing through `compiler.assembler.share_register` (`REG-Share`).
  - The core's allocator (Phase 8) mapping internal virtual registers to physical registers (`REG-Phys`) and stack spill offsets, reached by DOIR-source backends through `compiler.assembler.*`.
  - Calling convention queries (`compiler_impl.prologue`, `compiler_impl.epilogue`, `compiler_impl.pass_arguments`, `compiler_impl.call`, `compiler_impl.emit_return`, plus `load_spill`/`store_spill` and `emit_import_stub`).
  - The `compiler.assembler` bootstrap names the allocator reads (`H-Boot`): the register classes (`caller_saved_registers`, `callee_saved_registers`, `argument_registers`, `scratch_registers`, optional `float_*_registers`), frame/callee-saved accessors, `pin_register`, `share_register`, `register_for`, `return_register` and `begin_register_allocation`.
  - Object output (`O-Fixup`, `O-Format`), now that calls cross functions: the `emit_function(entity, target)` query, a function's bytes per section with its patches and relocations, and `place_sections(target)`, which joins and aligns contributions, assigns addresses and resolves internal relocations.
    `compiler.relocate`, `compiler.sections.set_address` and the writer's floor accessors (`compiler.sections`, `compiler.symbols`, `compiler.relocations`), and the `compiler_impl.write_object` hook.
  - `machines/x86_64.doir` (System V AMD64) alongside `format.elf.doir` and `format.hex.doir`, each pairing with any operating system (`OS-Target`): Linux with ELF, freestanding with ELF or hex.
    The header constants (`e_machine`, `EI_OSABI`, the interpreter) are defined in the backends file, so neither the machine nor the operating system names the format.
- **Verification:** `test_call.doir` compiles and executes non-inlined calls; bindings aliased via `compiler.assembler.share_register` occupy the identical physical register.
  On Linux with ELF, `readelf -a` accepts the file, it runs, and each libc import is a dynamic relocation; freestanding with ELF has no `PT_INTERP`; freestanding with hex, read back with `objcopy -I ihex -O binary`, is byte for byte the flat image.
  Linux paired with the flat format is rejected under `O-Format`, annotating a libc `load_from_library`.
- **Status:** Done.
  `compiler.assembler.share_register` replaces `std.unsafe.share_register` (`std.unsafe` retired), `compiler.assembler.pin_register` records explicit physical pins, and repeated `compiler.assembler.*_registers` range calls (including scratch and optional float banks) build per-target `RegisterProfile`s consumed by `doir.core.regalloc`.
  `doir.core.host` and `doir.emission` implement dynamic library loading (`compiler.load_library`, `load_from_library`, `set_symbol_name`), static storage (`std.static.allocate`, `allocate_read_only`, `compiler.sections.pointer_at`), `MEM-String` rejection of raw comptime string literals at runtime, and `O-Format` rejection when `object.dynamic_imports == 0` is paired with dynamic imports.
  Query-owned emission in `doir.emit` (`LowerFunction`, `AllocateRegisters`, `EmitFunction`, `PlaceSections`) isolates per-function `Contribution` buffers and relocations with early cutoff, materializes register spills and stack arguments via `load_spill`/`store_spill`/`load_stack_argument`, resolves internal and local-label relocations, and retains unresolved import relocations for the format writer.
  `doir.comptime` provides the target-independent Mizu comptime bridge over `doir.core.backends.mizu` so comptime hooks and `compiler_impl.write_object` run identically regardless of target architecture.
  `machines/x86_64.doir` implements the full System V AMD64 backend (`u1`..`u64`, `i8`..`i64`, `f32`/`f64`, `rbp`-anchored 16-byte-aligned frames, spills, >6 GPR and >8 XMM arguments, SSE2 floats, `lea [rip+disp32]` static addressing, and `emit_import_stub` `ff 25 <disp32>` indirect GOT jumps), paired cleanly with `formats/format.hex.doir` (I32HEX with `04` extended linear addressing) and `formats/format.elf.doir` (machine-neutral ELF64 emitting freestanding executables without `PT_INTERP`/`PT_DYNAMIC` or dynamic executables with `PT_PHDR`, `PT_INTERP`, `.hash`, `.dynsym`, `.dynstr`, `.rela.dyn`, `.plt`, `.dynamic`, `.got`, and full section headers).
  `tests/native_run.py` (wired into `tools/test_all.py`) builds, `readelf -a`-validates, `objcopy`-compares, and natively executes the Linux x86-64 ELF, freestanding ELF, freestanding Intel HEX/flat parity, Mizu-parity call, and `O-Format` rejection suites in `tests/native/`.

### Phase 10: Native `std` and the Core as Comptime Host
- **Goal:** `std` and `std.os` have complete native implementations in the core while remaining libraries read from disk, and the core runs comptime by jitting it.
- **Deliverables:**
  - OS primitives added to `libfp` and `bc-threads` (POSIX, Windows, WASI) covering the full `std.os` contract (files with seek/rename/flags/errors, directories, process/env/args, page memory, monotonic and wall-clock time, threads/locks/conditions, and heap) so `doir-core` never imports `core.sys.*` or `core.stdc.*`.
  - A native body for every prototype (`T-Intrinsic`, `I-Extern`), in `doir.core.std.{numbers, memory, os}`: numbers, conversions and checked comptime memory with the semantics of §13 and §14, `std.os` through `libfp` and `bc-threads` (`OS-Sig`, behind an injectable OS/sandbox table), and the remaining Phase 10 `std.meta`, `diagnostics`, `attributes`, `packs`, `source_location`, and comptime-memory hooks in `HostServices`; the JIT inlines or calls them while `compiler.doir`, `standard.doir` and `standard.os.doir` stay library files read from disk (cached as serialized modules in Phase 11).
  - Unified `doir.core.comptime` over `JitBackendPlugin` v2 (`H-Host`), running comptime natively on `x64` JIT by default on x86-64 with Mizu as portable fallback and second host (`H-Det`, selectable via `--comptime-host=jit|mizu`), under the wall-clock `IL-Steps` deadline and 64 MiB `IL-Memory` comptime heap budget with checked comptime memory (`MEM-Comptime`, `MEM-Stack`, `MEM-Static`, `MEM-String`, `MEM-Access`, `MEM-Heap`); Phase 5's primitive bodies become `std`'s, so comptime and the program run the same code.
- **Verification:** The core-profile `std` and live `std.os` test suite passes in `doir-core`; the same comptime run on the JIT and on Mizu gives identical answers and diagnostics (`H-Det`); `tests/software_float.py`'s cases give the native floats the emulated ones' bits, NaN payloads aside.
- **Status:** Done.
  Portable OS primitives landed in `libfp` (`fp.os`, `fp.io.directory`, extended `fp.io.descriptor` flags/seek and `fp.io.file` rename/unlink) and `bc-threads` (`bc.thread.wallClock`/`WallTime`, `bc.condition` `Lock`/`Condition`) across POSIX, Windows, and WASI so `doir-core` and `DOIR` never import `core.sys.*` or `core.stdc.*`.
  `doir.core.std.{numbers, memory, os}` implement native numeric/float queries and helpers, checked comptime memory (`ComptimeMemory` with 64 MiB `IL-Memory` cap, frame lifetimes, read-only static guards, and UAF/double-free/OOB detection), and the complete `std.os` contract behind an injectable `OsTable` (with comptime heap redirection and trapped `std.os.process.exit`).
  `doir.core.host_reflection`, `doir.core.host_memory`, and `doir.core.host` complete the Phase 10 `HostServices` surface (`std.meta.*`, `std.attributes.*` with `C-Order`, `std.packs.*`, `std.meta.source_location.*`, `std.diagnostics.{info, warning, error}`, `std.is_comptime_evaluation` / `comptime_to_runtime_if_needed` `C-Stage`, and checked comptime memory hooks), while `compiler.doir`, `standard.doir`, `standard.emulated.doir`, and `standard.os.doir` remain libraries read from disk.
  `JitBackendPlugin` v2 (`doir_jit_backend_v2`) adds comptime configuration and structured `TrapCode` reporting to both `doir-core:x64` (invoker-saved `TrapUnwindFrame` + sealed RX unwind/poll stubs with 1024-iteration cooperative `IL-Steps` wall-clock deadline polling, checked comptime memory, `N-Undefined` traps, and direct C-ABI `std.os` calls) and `doir-core:mizu` (checked comptime memory instruction and portable `callOsSymbol` dispatch).
  `doir.core.comptime` unifies comptime execution across `bin/doir-core` and `bin/doir` (`--comptime-host=jit|mizu|auto`, defaulting to native `x64` JIT on x86-64 with `mizu` as fallback and differential twin).
  Verified by `core/bin/doir-core-std-suite` (reflection, numeric limits, `C-Stage`, attributes, diagnostics, checked comptime memory/traps, and live `std.os` on both `x64` and `mizu`), `core/tests/float_parity.py` (10,400 binary32/binary64 cases matching `software_float.py` bit-for-bit across `x64` and `mizu`), and `tests/hdet_diff.py` (`H-Det` corpus and byte-for-byte ELF/HEX/flat/Mizu artifact parity between `jit` and `mizu`).

### Phase 11: Module System and Two-Tier Module Cache
- **Goal:** Separate library compilation and disk-backed module caching over `ecrs.serialization`, so `std` and user libraries never have to be reparsed when unchanged and private body edits do not recompile importers.
- **Deliverables:**
  - Import dependency graph and staleness planner across `std.import(path)` (`I-Import`, `I-Export`, `R-Merge`, `Q-Cycle`, `M-Freeze`), tracking source content hashes and exported interface hashes so only modules whose source or imported interfaces changed are recompiled.
  - Two-tier serialized module artifacts on disk over `libECRS`'s `ecrs.serialization`:
    - A thin exported interface (exported prototypes, frozen types/modifiers/layouts, exported constants, and symbol table) loaded eagerly by `std.import(path)` so importers do not pull in private internals or non-inlined function bodies.
    - A full serialized module snapshot (complete frozen `ecrs.Context`, `Strings`, `Positions`, bodies, and comptime definitions) hydrated lazily on demand when inlining, comptime evaluation, `std.meta.*` reflection, or LSP needs deeper detail.
  - Both `doir-core` (waterfall) and full `DOIR` (memoized `doir.imports.Import` queries with early cutoff) wired through `std.import(path)`, including compiling/linking imported non-inlined functions and caching `compiler.doir` / `standard.doir` / `standard.os.doir` through the same module cache.
  - Cross-file LSP (`definition`, `hover`, `references`, `rename`, and open-document shadowing for imports, completing the Phase 3 deferral).
- **Verification:** Cold parse vs cached module load yields identical entity IDs, types, values, and diagnostics; editing a private function body recompiles only the edited module without invalidating downstream importers; cyclic imports report `Q-Cycle`; imported types reject modification under `M-Freeze`; cross-file LSP navigates and renames across `std.import`.
- **Status:** Done.
  `libECRS` (`ecrs.serialization`, `ecrs.relation`, `ecrs.hooks`) adds subgraph serialization (`serializeSubgraph`) and incremental splice deserialization (`deserializeInto` with `externalBindings`, `preboundSlots`, and `SpliceConflict` reporting) over `RelatesEach` / `visitEntities`.
  `doir.core.imports` implements `std.import(path)` across both `doir-core` and full `DOIR` with export projection (`I-Import`, `I-Export`, `I-ExportPath`, `I-ExportNS`), namespace merging (`R-Merge`), imported type immutability (`M-Freeze`), cyclic import detection (`Q-Cycle`), and full emission/lowering of imported runtime functions on both Mizu and native x86-64.
  `doir.core.modules` and `doir.core.modules_codec` implement the two-tier `DOIM` v1 `.bin.doir` binary format: an eagerly loaded span-free Tier 1 exported interface (types, frozen modifiers, constants, prototypes, and `interfaceHash`), demand-hydrated per-body Tier 2 snapshots (`LazyBody`) for inlining, comptime, and reflection, and automatic `TargetSensitivity` tracking (`portable` vs target-specific).
  `doir.module_cache` wires opt-in `--module-root <dir>` mirrored `.bin.doir` caching (`<dir>/<relpath>.bin.doir`, `_std/standard.bin.doir`, `_external/<hash>-<stem>.bin.doir`) with header-only staleness checks, early cutoff on dependency `interfaceHash`, and zero disk writes when omitted; `doir.modules` and `doir.printer` add `doir module [-o out.bin.doir] [--strict-portable] [--bundle-deps]` unified library bundling and `doir module --humanize [--interface-only]` `.bin.doir`-to-`.doir` rendering.
  Cross-file LSP (`doir.lsp.{session,semantics,store}` and `doir.lsp.features.{definition,typedefinition,hover,highlights,references}`) adds `std.import` navigation, multi-file references/rename, live open-document shadowing (`Evaluation.readFileHook`), source-less `.bin.doir` hover, and `--module-root` warm cache support, verified across `tests/lsp_test.py`, `tests/native_run.py`, `tests/mizu_run.py`, `tests/conformance.py`, and full-stack `tools/test_all.py --wasi`.

### Phase 12: User-Defined Passes, Level Checks, and Declared Pipelines (`L-Bind`, `L-Sema`, `L-Lower`)
- **Goal:** Eliminate all hardcoded pass pipelines so every level declares its own checks (`compiler.levels.check`) and every lowering edge declares its own pass schedule (`compiler.levels.lower_to`), with user-defined DOIR functions bound via `compiler.levels.bind_pass` executing as first-class checks and passes alongside compiler-provided ones.
- **Deliverables:**
  - **Unified Pass & Check Registry (`doir.passes`) + Schedule AST:**
    - Parses and executes real schedule expressions (`sequential(...)`, `parallel(...)`, `depth_first(...)` / `depthFirst(...)`, `breadth_first(...)` / `breadthFirst(...)`, `until_stable(...)`, bare pass names, and `""` pass-through) with zero hardcoded fallback schedules or boolean pass flags.
    - Every compiler-provided pass (`inline_functions`, `assign_registers`, `materialize_immediates`, `materialize_labels`, `lower_functions`, `place_sections`, `write_object`) and check (`nameReuse`, `functionArity`, `typeCheck`, etc.) registers in the same registry as `compiler.levels.bind_pass` functions.
    - Descent walks every declared edge along the tower path top-down (`program -> ... -> std -> target -> builtin`), retiring each level along the way (`L-Erase`).
  - **Bound Checks (`L-Sema`) & Bound Passes (`L-Bind`):**
    - Unified signature `(entity: compiler.entity) -> void` or `(entity: compiler.entity) -> <integer>` (covering both `std.meta.entity` above `std` and `compiler.entity` below `std`).
    - Enforces `L-Bind` freezing visibility (`LevelOf(f) ∈ Below(T)` for a check on `T`; `LevelOf(f) ∈ {T} ∪ Below(T)` for a pass on `F -> T`).
    - Executes bound checks and passes through the comptime JIT (`doir.core.comptime`, x86-64 native JIT with Mizu `H-Det` twin); `L-Sema` checks run as memoized per-entity queries (`CheckEntity`) during level ascent, and `until_stable` iterates while a pass mutates the store or returns nonzero (with a bounded iteration cap).
  - **Store Inspection & IR Rewriting Hooks (`std.meta.ir` + floor hooks):**
    - Inspection: `is_call`, `callee`, `has_body`, `is_block`, `parent`, `statement_count`, `statement`, `is_constant`, `constant_integer`.
    - Rewriting: `replace_callee`, `replace_argument`, `replace_uses`, `create_constant`, `insert_call`, `remove_statement` (plus `compiler` floor entity/diagnostic hooks for passes below `std`), respecting `L-Erase` and store mutation tracking for `until_stable`.
  - **Declared Schedules on All Existing Backends:**
    - Split `std.level -> target` (`inline_functions`) and `target -> builtin` (`sequential(assign_registers, materialize_immediates, materialize_labels, lower_functions, place_sections, write_object)`) cleanly across `reference/backends.doir`, `machines/{mizu,x86_64}.doir`, `tests/native/backends.*.doir`, and the default backend — with zero implicit or hardcoded emission steps.
- **Verification:** A user-defined `L-Sema` check (e.g. forbidding recursion or forbidden callees) rejects violating programs with an annotated diagnostic and memoizes per entity on incremental edits; a custom level above `std` with a `bind_pass` lowering pass rewrites high-level calls into `std` IR via `std.meta.ir` and compiles & executes natively on Linux x86-64 ELF and Mizu; `until_stable` converges a multi-step rewrite; `H-Det` parity holds between `x64` JIT and `mizu`; removing `write_object` from an edge writes no object; all existing conformance, native, Mizu, LSP, and simulation suites stay green.
- **Status:** Done.
  - **Declared Pipelines, Checks, and User Passes:** `doir.passes`, `doir.schedules`, `doir.tower`, and `doir.core.host_ir` eliminate hardcoded pass pipelines and register compiler checks (`nameReuse`, `functionArity`, `typeCheck`, etc.), compiler passes (`inline_functions`, `assign_registers`, `materialize_immediates`, `materialize_labels`, `lower_functions`, `place_sections`, `write_object`, `jit_load_memory`), and user `compiler.levels.bind_pass` functions in one unified registry driven by declared `compiler.levels.check` / `compiler.levels.lower_to` schedules (`sequential`, `parallel`, `depth_first`, `breadth_first`, `until_stable`, `""`), enforcing `L-Bind` visibility and `M-Freeze` read-only checks with memoized `CheckEntity` queries.
  - **Plugin-Free DOIR-Backend Native JIT & Baked-In Portable Mizu:** `DOIRcore` bakes portable Mizu directly into `doir.core.mizu_jit` (with full WebAssembly `return_call_indirect` tail-call elimination in `mizu` + `doir.core.mizu_jit`) and exposes an in-process `doir.core.jit.NativeEngine` hook, retiring the dynamic JIT plugin system, `DOIR/core/backends/` (~5,200 lines), and `DOIR/source/doir/jit_fallback.d` (1,030 lines).
  - Full `DOIR` drives native x86-64 comptime JIT directly through the real DOIR backend stack (`machines/x86_64.doir` + `os/os.comptime.doir` + `formats/format.jit.doir` + `reference/backends.comptime_x64.doir` + `doir.emit.emitStandaloneFunction` + `doir.jit_loader` + `doir.jit_native`), cached in process memory and `_backends/*.bin.doir` with persistent per-revision `Jit` slot reuse and full comptime safety (`ComptimeMemory`, `IL-Steps` deadline polling, W^X trap unwinding, `N-Undefined`/`N-Overflow`/`DG-Assert`/`HostServices`/`std.os.*`).
  - `compiler.jit_backend(level)` overrides which DOIR level compiles comptime JIT code (selecting baked-in Mizu or any custom native DOIR backend), and `doir run <program.doir | program.mizu>` executes compiled Mizu binaries in-process regardless of host architecture (`doir.mizu_runner`, verified by `tests/mizu_run.py`).
  - Verified across all 8 workspace packages (`tools/test_all.py --wasi`, including both WASI single-threaded and threaded suites), `tests/hdet_diff.py` bit-for-bit parity between DOIR-backend native JIT and baked-in Mizu, `tests/mizu_run.py`, `tests/native_run.py`, `tests/lsp_test.py`, and `tests/conformance.py`.

### Phase 13: Embedding *(Complete)*
- **Goal:** The core and full compiler are C-embeddable libraries across x86-64 and `wasm32-wasi`, exposing all three DOIR JIT tiers over a unified C99 ABI.
- **Deliverables:**
  - **Three JIT tiers over one opaque `doir_context_t*` handle:**
    1. **Mizu JIT** (`doir_mizu_jit_create`, `libdoir_core` + `core/include/doir_core.h`): `P-Core` waterfall + baked-in portable Mizu VM (`doir.core.mizu_jit`) + `libffi` closures (`mizu.ffi.libffi` `ffi_closure_alloc`/`ffi_prep_closure_loc`/`ffi_closure_free`) so `doir_address_of` returns a directly callable C function pointer on native OSes (`NULL` on `wasm32-wasi`).
    2. **Core JIT** (`doir_core_jit_create`, `libdoir_core` + `core/include/doir_core.h`): `P-Core` waterfall + standalone DOIR-source native x86-64 JIT (`doir.core.{emission, jit_loader, emit, jit_native}`, compiling through `machines/x86_64.doir` + `os/os.comptime.doir` + `formats/format.jit.doir` into strictly W^X `RX` pages).
    3. **Full JIT** (`doir_full_jit_create`, `libdoir` + `include/doir.h` extending `doir_core.h`): `P-Full` query compiler (`doir.capi`, `doir.build.evaluateForJit`), custom towers with `bind_pass` + `until_stable`, `compiler.jit_backend(level)` override, and incremental byte-range edits (`doir_edit_source`, `doir_reload_source`, `doir_full_revision`) with selective per-function re-JIT invalidation.
  - **Zero embedded `.doir` sources:** Callers supply disk directories (`prelude_dir`/`backend_dir`), in-memory prelude strings, exported `.bin.doir` snapshots (`doir_export_std_bin`/`doir_export_backend_bin`), or a pure-VFS `read_file` callback; both generic stateful `doir_host_fn_t` and raw `extern(C)` `doir_register_native_fn` callbacks work across all three tiers, alongside default `DOIR_OS_SANDBOXED` `std.os` sandboxing (`doir_set_os_policy`), cooperative `doir_set_timeout_ns`, trap-safe `doir_address_of`, structured `doir_trap_t`, and formatted Ariadne diagnostics.
  - **Self-contained C99 library targets & strict C99 hosts:** `core/tools/build_capi.py` builds `libdoir_core.{a,so}` and `bin/wasi/libdoir_core.a` (verified by `core/examples/embed_host.c` + `core/tests/embed_test.py` on native static/shared and `wasm32-wasip1` under Node); `tools/build_capi.py` builds `libdoir.{a,so}` without OpenSSL/`bc-fetch` (verified by `examples/full_embed_host.c` + `tests/embed_full_test.py`).
  - **CI performance budget & 3-JIT release benchmark:** `core/tests/jit_budget.json` + `core/tests/jit_budget.py` enforce startup, compile, dispatch, and hot-loop budgets in `tools/test_all.py`; `tests/bench_three_jits.py` benchmarks Mizu JIT vs Core JIT vs Full JIT head-to-head in `-O3 -release` (Linux x86-64: warm startup **2.3 / 4.1 / 7.2 ms**, 64-fn compile **1.8 / 39.3 / 54.6 ms**, single-function incremental edit + re-JIT **4.2 / 42.8 / 0.91 ms**, `doir_address_of` dispatch **101 / 13.4 / 13.2 ns**, `fib(30)` **121.6 / 6.49 / 6.38 ms**, `sum_to(5M)` **132.9 / 5.02 / 5.09 ms**).
- **Verification:** `core/tests/embed_test.py` (static, shared, and `--wasi-only` under Node), `core/tests/jit_budget.py`, `tests/embed_full_test.py` (static and shared), and `tests/bench_three_jits.py` all pass with strict `-std=c99 -Wall -Wextra -Werror -pedantic`, wired into `tools/test_all.py --wasi`.
  (ARM64 native JIT, macOS universal Mach-O, WebAssembly, and C backends are scheduled in Phase 18 so Phases 12–17 keep focus on the full x86-64 compiler.)

### Phase 14: Multi-Target Builds and Target Bridges — **Complete**
- **Goal:** Retargeting via machine signatures (`T-Sig`) and heterogeneity inside a single build: a build names a set of targets (`T-Value`), and one program can call code lowered for more than one of them.
  Chapter 7 cannot run without this.
- **Status (Complete):**
  - **4-layer orthogonal backend composition (`architectures/`, `abis/`, `os/`, `formats/`):** Renamed `machines/` to `architectures/` (`architecture.x86.doir`, `architecture.mizu.doir`, `architecture.mizu.instructions.doir`) and split calling conventions into `abis/` (`abi.x86.sysv.doir`, `abi.x86.win64.doir`, `abi.mizu.doir`), keeping `os/` architecture-agnostic and `formats/` architecture- and OS-agnostic; `doir.tower.pastes` enforces at most one OS, one format, and one ABI per target (`OS-Target`).
  - **Microsoft x64 (Win64) ABI & PE32+ executable format (`format.pe.doir`):** Added `compiler.assembler.unified_argument_slots()` (`rcx/xmm0`..`r9/xmm3`), 128-bit `movdqu` GPR+XMM6..12 callee-saved register preservation (`load_xmm128`/`store_xmm128`), 32-byte shadow space, `[rbp + 48 + 8*index]` incoming stack arguments, and full PE32+ executable emission in `formats/format.pe.doir` (DOS/COFF/240-byte PE32+ Optional Header, `.text`, `.rdata`, `.data`/`.bss`, W^X `.thunk` stubs via `compiler_impl.emit_import_stub`, and DLL-grouped `.idata` with IAT, Import Directory Table, ILT, and Hint/Name entries verified with `llvm-readobj` and `llvm-objdump`).
  - **Multi-target tower, `T-Live`, `T-Split`, `T-Device`, `T-Bridge`, `T-Order`, and `O-Bundle`:** Implemented `std.targets.compile_for` (`doir.core.modifiers.applyTarget` + `doir.core.host.compileForHook`), `doir.multitarget` (`analyzeLiveness`, `analyzeBridges`, `TargetStats`), dependency-driven `T-Split` memoization with `O(N+E)` fixed-point target-dependent eviction (`doir.semantics.evictTargetDependent`, `countLevelSharing`, per-target `R-Unqual` visibility, and `stderr` sharing summary on multi-target builds), internal `EffectKind`/`EffectEdge` state-token effect chains with `EffectKind.bridgeBarrier` (`T-Order`, verified in `doir.core.lowering.verifyEffectOrder`), isolated per-target `Emission`s (`O-Artifact` collision checks + `compiler.artifacts.*` thin artifacts for `write_bundle` and host bridges), and per-target deterministic label slot numbering.
- **Verification:** Full-profile conformance (`47/47`, including `T-Live`, `T-Bridge`, `T-Order`, `T-Split`, `T-Device`, `O-Bundle` accept/reject cases) and `tests/multitarget_run.py` (5/5: `O-Bundle` x86-64 ELF + Mizu unpacked, executed natively + via `doir run`, and byte-for-byte identical to single-target builds; executable System V ELF → 6-argument Win64 flat-binary kernel `T-Bridge` + `T-Order` memory barrier + `T-Device` running natively on Linux x86-64; dual-target Linux ELF + Windows PE32+ verified with native execution + `llvm-readobj`/`llvm-objdump`; `O-Artifact` cross-target collision rejection; diagnostic verification), wired into `tools/test_all.py`.
  (macOS `os.macos.doir`, `format.macho.doir`, `format.universal.doir`, and `architectures/architecture.arm64.doir` follow in Phase 18.)

### Phase 15: Standard Library (`std`) Integration — **Complete**
- **Goal:** Self-contained `standard.doir` compiled over multiple machine targets.
  DOIR compiles `standard.doir` from source over its DOIR-source backends, and the core's native `std` (Phase 10) is the reference their results are checked against.
- **Status (Complete):**
  - **Parameterized 32/64-bit x86 architecture, 32-bit `x86_32` emulated backend, and 4-layer starter templates:**
    - Parameterized `architectures/architecture.x86.doir` (with `architectures/architecture.x86.64.doir` alias), renamed 64-bit ABIs to `abis/abi.x86_64.sysv.doir` and `abis/abi.x86_64.win64.doir`, and added 32-bit `abis/abi.x86_32.sysv.doir` (System V i386 / cdecl, `pointer_bits = 32`, lacking `u64`/`i64`/`f64`, defining only minimal `std` primitives so integer operations and IEEE-754 `f32` arithmetic run 100% through `std/standard.emulated.doir`).
    - Parameterized `formats/format.elf.doir` (ELF32 + ELF64) and `os/os.linux.doir` (ILP32 + LP64 struct layouts, `stat`, `time`, `pthread_mutex_t`, `pthread_cond_t`).
    - Added minimal + commented optional 4-layer backend starter templates in `reference/architecture.doir`, `reference/abi.doir`, refreshed `reference/operating_system.doir` and `reference/format.doir` (with `reference/machine.doir` kept as a backwards-compatible overview).
  - **Target-aware `T-Optional`, `C-Splice`, `TF-Overload`, `I-Extern`, `std.functions.address`, and strict `OS-Sig`:**
    - `std.numbers.{integer_available, float_available}` inspect the active target's `machine.*` namespace (`T-Optional`, `H-Target`), and `doir.core.evaluation` implements `C-Splice` skipping untaken comptime `std.if` branches so absent optional types (`u64`/`i64`/`f64` on `x86_32`) are parsed but never resolved, typed, or evaluated.
    - Implemented `TF-Overload` (`std.meta.functions.{create_overload_set, add_overload}`, lexical-order query-backed resolution preferring the unique viable exact match, else the unique viable generic match) and `std.functions.address`.
    - Implemented general `I-Extern` symbol binding, lazy specialized lowering of `std/standard.emulated.doir` and `std/standard.os.doir`'s `os.emulated`, `targetPointerBits` propagation across target switches, comptime `std.pointers.null()` folding in runtime bodies, and strict `OS-Sig` validation against `reference/operating_system.doir` (while keeping comptime `std.os.*` served by the native build host via `doir.core.std.os`, `OS-Comptime`).
    - Upgraded `architectures/architecture.mizu.doir` with sub-64-bit integer normalization (`mizu.normalize`) and IEEE-754 `-0.0`/`NaN`-compliant `float.{negate, is_negative, is_positive}`.
- **Verification:** `tests/std_run.py` (4/4, wired into `tools/test_all.py`) verifies:
  1. One 3-target `O-Bundle` compiling `tests/test_standard.doir` over `x86_64` (ELF64 hardware SSE2), `x86_32` (ELF32 minimal primitives + software-emulated integers & IEEE-754 `f32`, `u64`/`i64`/`f64` dropped via `T-Optional` `C-Splice`), and `mizu`, with exact four-way bit-for-bit `f32` parity across `x86_64`, `x86_32`, `mizu`, `DOIRcore` native `std`, and Python's IEEE-754 oracle (`20f686ba`).
  2. Dual-target live Linux `std.os` on both `x86_64` and `x86_32` (`OS-Comptime` `page_size()`, `files.{print, open, write_all, size, seek, read_all, close, remove}`, `heap.{allocate, reallocate, free}`, and `threads.{create_lock, create, acquire, release, join, free_lock}` via `std.functions.address`).
  3. Freestanding Mizu `std.os` (`OS-Comptime` host `page_size()` + runtime `-errors.unsupported` / null heap).
  4. Windows x86-64 PE32+ cross-compile over `os/os.windows.doir` + `abis/abi.x86_64.win64.doir` + `formats/format.pe.doir` inspected with `llvm-readobj --coff-imports`.

### Phase 15.5: Incremental Minimal-Core ECRS Convergence, Portable SIMD (`std.vector`), `f16`/`bf16`, and Standalone x86-64 Systems
- **Goal:** Converge `query-prototype` incrementally in strictly green slices until it matches the `minimal-core` ECRS architecture and specification contracts (`doir.spec.md` and [`docs/minimal-core-spec.md`](docs/minimal-core-spec.md)) on top of Phase 15's working compiler and Mizu's 50-op 128-bit SIMD + `f16`/`bf16` VM (`DOIR/mizu` `a363e2a`), cutting ~12–18k redundant production D lines without feature loss and retiring the orphan `minimal-core` branch upon completion.
- **Compatibility & Verification Policy:**
  - Keep existing C99 `libdoir_core` / `libdoir` `doir_context_t*` APIs strictly additive (adding `doir_builder_*`).
  - Bump `.bin.doir` schema version cleanly on schema changes rather than carrying legacy deserializers.
  - Gate every merged slice on `PATH="/home/j/Dev/Packages/ldc/build/install/bin:$PATH" python3 tools/test_all.py --wasi`, `python3 tools/sync_shared.py --check`, `uv run DOIR/tools/doir_doc.py --check`, `python3 DOIR/core/tests/jit_budget.py`, and `bin/doir-simulate`, tracking irreducible compiler-core SLOC separately from LSP, generated `tables.d`, printer/formatter, C99 `capi`, and docstrings at every wave boundary.

#### Wave 1: ECRS Schema & Level-0 `compiler.attributes` / `compiler.builder` Foundation
- **Deliverables:**
  - **Target-Keyed Core Components (`T-Split`):** Store `Alias_τ`, `TypeOf_τ`, `Comptime_τ`, `FieldLayout_τ`, `VirtualReg_τ`, `PhysicalReg_τ`, and `CodeSpan_τ` using ordinary static ECRS components for `τ == 0` (zero overhead in `DOIRcore` and single-target builds) and lazy `perTargetComponent!C(τ)` for `τ >= 1`, selected by `Evaluation.activeTarget`.
  - **Unified Schema & Pinned IDs `1..21` (`AT-Core`):** Replace `Pointer(pointee, length)` with `PointerInformation(kind, pointee, element_count)` (`pointer`/`array`/`function_pointer`/`vector`), widen `Flags` to `u64` (adding `Integer`, `Terminator`, `Vector`, `BFloat`), pin core attribute IDs `1..21` (`22..63` reserved; user attributes start at `64`), and bump the `.bin.doir` codec schema.
  - **>64-Bit `Comptime` Values:** Represent >64-bit comptime values (128/256/512-bit vectors and future aggregates) via `ComptimeKind.vector` holding `entity = vectorType` and `bits = StringId` into `doir.core.strings.Strings` (`bc.interner`), keeping `Comptime` POD across `HostServices`, O(1) hashable for early cutoff, automatically remapped in `.bin.doir` `LocalTables`, and compliant with `MEM-Escape`.
  - **Zero-Alloc Level-0 `compiler.attributes` & `compiler.field_of`:** Expose `compiler.attributes.{id_of_type, id_of_name, set_attribute_id, has, mark, set, get, query_count, query_at, active_target}`, `compiler.field_of`, `compiler.retype_string`, and `compiler.handle_equal` in `reference/compiler.doir`; return a zero-allocation POD virtual handle (`ComptimeKind.coreAttribute`, `{ entity: target, bits: id | (τ << 32) }`) for pinned core IDs `1..21` projected directly from `libECRS`, and store a `RelatesEach` `ComptimeAggregate` for user struct attributes (`id >= 64`).
  - **Canonical `compiler.builder` & C99 `doir_builder_*` (`IR-Build`, `IR-Invariants`, `IR-Determinism`, `IR-Clone`):** Expose all 8 declaration builders, `clone_block`, rewrite helpers, and `ExtraSuccessor` at Level 0 and additively on `libdoir_core` / `libdoir` C99 headers; keep legacy `std.meta.*` `HostServices` hooks working alongside Level 0 during Waves 1–2 so Phases 1–15 stay green at every slice.
- **Verification:** Programmatic builder round-trip tests (D, DOIR, and C99 `doir_builder_*`), `AT-Query`/`AT-Core` zero-allocation and `M-Freeze`/`E-Remap` tests, `.bin.doir` round-trip tests, `jit_budget.py`, `doir-simulate`, and full `tools/test_all.py --wasi`.

#### Wave 2: Portable SIMD (`SIMD-Vector`, `SIMD-Legalize`) & Half-Precision (`f16`/`bf16`)
- **Already complete in `DOIR/mizu` (`a363e2a`) and `architectures/architecture.mizu.instructions.doir`:**
  - Concrete Mizu provides **32 × 128-bit vector registers** (`Registers.v(0..31)` at indices `256..287`, disjoint from scalar `0..255`, backed by `memory[256..319]`), **50 stateful-width SIMD instructions** in `mizu.vector.*` (`31` integer/memory/lane/shuffle/bitmask/bitwise/wrapping/shift/`setIf*`/`*WouldOverflow*` + `19` `f32`/`f64`/`f16`/`bf16` arithmetic/FMA/`setIf*`/convert/promote/pack), **4 scalar `f16`/`bf16` `f64`-interchange conversions**, static verification, portable snapshot & thread/coroutine inheritance, `examples/simd.d`, and regenerated `architecture.mizu.instructions.doir` (`tools/gen_mizu.d`).
- **Deliverables (built directly on Wave 1's `PointerInformation`, `ComptimeKind.vector`, `compiler.attributes`, and `compiler.builder`):**
  - **Types & Layout:** Implement `std.types.{vector, is_vector, vector_lane_count}` (`n ∈ {2, 3, 4, 8, 16, 32, 64}`), `D-Assert` peeling in `doir.core.typing`, and `vec3` layout with spec size `3 * size(T)` and power-of-two alignment `min(nextPow2(size), 128b)` (`stride = 16B` for `vec3<f32>`).
  - **Half-Precision (`f16` / `bf16`):** Add `compiler.bfloat_base_type`, `Flags.BFloat`, `ReservedUnique.bfloat`, `std.numbers.{bfloat, is_bfloat, float_available(16), bfloat_available(16)}`, float-literal rounding in `folding.d`, double-rounding-free `f64`/`f32` interchange lowering, and `std/standard.emulated.doir` parity.
  - **28-Op `std.vector.*` Surface:** Standardize `std.vector.shuffle_bytes(table, indices)` as single-table `binary_t` (index `>= byte_size` or bit 7 set writes zero), implementing comptime folding, `doir.core.mizu_jit`, and `std/standard.emulated.doir` scalar lane fallback.
  - **Legalization, Vector Register Classes & Backends:** Implement `SIMD-Legalize` as a pure-DOIR `bind_pass` splitting vectors wider than hardware width; add `compiler.assembler.vector_{argument, caller_saved, callee_saved, scratch}_registers` and 16-byte aligned spill slots to `doir.core.regalloc`, `abis/abi.mizu.doir`, `abis/abi.x86_64.sysv.doir`, and `abis/abi.x86_64.win64.doir`; lower in `architectures/architecture.mizu.doir` and in `architectures/architecture.x86.doir` targeting a **universal x86-64 SSE2 baseline plus opt-in comptime feature flags** (`SSSE3`/`SSE4.1`/`AVX2`/`FMA`/`F16C`).
- **Verification:** `H-Det` bit-for-bit parity (Mizu vs Native JIT vs `standard.emulated.doir`) across all 28 `std.vector.*` ops and `f16`/`bf16`, plus SIMD/half-precision tests in `tests/std_run.py`, `tests/mizu_run.py`, and `tests/native_run.py`.

#### Wave 3: Host/Engine Slimming, Semantic `WF-Term`, Pure-DOIR `lower_defers`, `Q-Library`, `CFG-Edge`, & `OPT-Block`
- **Deliverables:**
  - **Complete `HostServices` Migration:** Rewrite `std.meta.*`, `std.attributes.*`, and `std.meta.ir.*` in `std/standard.doir` as thin wrappers over Level-0 `compiler.attributes` / `compiler.builder`, and delete superseded D hooks from `doir.core.host_reflection` and `doir.core.host_ir`.
  - **Retire Dead & Syntactic Legacy Subsystems:** Delete Phase 7 legacy `source/doir/lowering.d` and `source/doir/comptime_hooks.d`; move `WF-Term` (`Flags.Terminator | Flags.Tail`, forbidding unreachable statements after a terminator), `B-Tail`, `WF-Order`, and `D-Return` into `doir.core.semantics`, switch LSP (using its shared frozen `Workspace`), `--corpus`, `simulation.d`, and `bench.d` onto the semantic engine, and delete `source/doir/checks.d`.
  - **Pure-DOIR `lower_defers` & Engine Consolidation:** Move `std.defer` lowering out of `doir.core.lowering` into `std/standard.passes.doir`; consolidate `Evaluation`'s callbacks behind `DemandHooks` (`WaterfallDemand` vs `QueryDemand`) while keeping `core/tests/jit_budget.json` green, and slim `doir.emit` / `doir.build` using target-keyed ECRS.
  - **Library Extensibility (`Q-Library`, `CFG-Edge`, `OPT-Block`):** Implement `compiler.levels.bind_query` (memoized pure library queries with automatic `Reads` tracking and early cutoff), `ExtraSuccessor` liveness/DCE preservation (`CFG-Edge`), and `OPT-Block` (`block_passes` dispatch) paired with real pure-DOIR implementations of the core 4-pass subset in `std/optimize.doir` (`constant_propagation`, `copy_propagation`, `dead_code_elimination`, `simplify_control_flow`); keep `I-Language` (`bind_frontend`) deferred to Phase 20.
- **Verification:** `lower_defers`, `Q-Library` early-cutoff, `CFG-Edge`, and `OPT-Block` end-to-end suites, LSP incremental `WF-Term` tests, 50-seed `doir-simulate`, `jit_budget.py`, SLOC reduction report, and full `tools/test_all.py --wasi`.

#### Wave 4: Standalone Systems, Mizu Parity, ELF Linking, & Pure-DOIR ELF DWARF
- **Cluster 4A — Language/ABI Completeness & Mizu Parity:**
  - Implement `MEM-Volatile`, `MEM-Atomic` (8/16/32/64-bit + 128-bit `cmpxchg16b` and Mizu narrow/128-bit atomic opcodes), `MEM-TLS` (`%fs:tpoff` / `R_X86_64_GOTTPOFF` + Mizu portable static/TLS payload segments and coordinated `mizu.portable_format` / `mizu.serialize` bump), `compiler_impl.{call_indirect, tail_call, tail_call_indirect}`, and full System V AMD64 eightbyte aggregate classification + C variadics in `abis/abi.x86_64.sysv.doir`.
- **Cluster 4B — Build Scripts, Visibility, & Linker Interop:**
  - Implement `O-Build` (`compiler.build.{executable, native_library, object_file, module}`), `O-Visibility`, `O-Linker` (`linker_metadata`, ID 19), and relocatable `.o` / shared `.so` emission in `formats/format.elf.doir`.
- **Cluster 4C — Pure-DOIR Debug & Unwind (`formats/format.elf_dwarf.doir`) & Branch Retirement:**
  - Implement Level-1 `formats/format.elf_dwarf.doir` emitting `.eh_frame` + DWARF v4 over `compiler.attributes` (`Location`, `CodeSpan_τ`, `PhysicalRegister_τ`, `TypeDefinition`, `FieldLayout_τ`, `ExceptionPersonality`).
  - Retire the orphan `minimal-core` branch once all Wave 4 verification gates pass.
- **Verification:** `llvm-dwarfdump --verify` (0 errors), scripted `gdb -batch` locals/backtraces, mixed-C `.o`/`.a`/`.so` linking with `cc -Wl,--gc-sections`, `std_run.py` atomics/volatile/TLS/defer tests, `core/tests/jit_budget.py`, and full `tools/test_all.py --wasi`.

### Phase 16: Graphics Target Backend (Chapter 6)
- **Goal:** Prove that a target is ordinary library code and that the same source runs on two targets, validating `[STD-Machine]`'s GPU subset mapping (SPIR-V / Vulkan / WebGPU WGSL).
  Chapter 6 is due before Chapter 4, so this phase starts as soon as Phase 7 makes the host ABI callable, and runs in parallel with Phase 15/15.5.
- **Deliverables:**
  - A backend for the graphics API written against `HostServices` (`H-Hook`, `H-Services`), with its own register classes, made a target and lowered onto `builtin` by its own descent passes (`L-Lower`):
    - Maps SSA scalars, `f16`/`bf16`/`f32`/`f64`, native `vec2`/`vec3`/`vec4` (`SIMD-Vector`), FMA, atomics, and structured `std.if`/`std.while`/`std.for` onto structured GPU IR merge headers before CFG flattening (`STD-Machine`).
    - Rejects non-GPU constructs (recursion, function pointers / indirect calls, `std.os` / heap / dynamic libraries, raw cross-address-space pointer casts, and unstructured irreducible `jump_to`) at ascent via `compiler.levels.check` (`L-Sema`).
    - Adds GPU address-space attributes (`storage`, `uniform`, `workgroup`, `private`), thread/workgroup builtins, barrier intrinsics, and host-to-device kernel dispatch through `T-Bridge`.
  - A port of that level to a second target for the web, with the concessions the port required recorded as a list.
  - The handle discipline that keeps entity ids out of host memory (`MEM-Escape`, `E-Remap`), tested by renumbering between levels while the backend holds handles.
    The table itself is Phase 7's (`H-ABI`).
- **Open Implementation Questions:**
  - Whether structured GPU control flow (`std.if`/`std.while`/`std.for`) lowers directly from high-level block IR before CFG flattening or reconstructs merge blocks from CFG dominance metadata.
  - How GPU storage/uniform/workgroup pointer address spaces interact with `std.pointers.{load, store}` (`MEM-Access`) and `T-Bridge` host-buffer marshaling.
- **Verification:** The same source compiled in two single-target builds, one per target, gives identical answers for every comptime query that reads no machine signature, and answers that read one differ only as the two signatures do (`H-Target`).
  Once Phase 14 exists the same check runs in one build over both (`T-Split`).
  `H-Det` is a claim about comptime hosts, not targets, and needs a second host to test (Deferred).
  The backend's pass count and lines of code are recorded, because they are the numbers Chapter 4 cites.

### Phase 17: Verifier and Conformance Corpus (Chapter 4)
- **Goal:** Make level legality a checkable property and every rule tag testable.
- **Deliverables:**
  - A legality verifier after each lowering for each target (`T-Legal`), extending Phase 7's read barrier: every entity read below the level just lowered for target τ satisfies that level's signature for τ, and nothing whose `Lowered` relation holds τ is still read.
  - A conformance corpus keyed by rule tag, with at least one file each tag alone decides (spec Part II — including the Phase 15.5 tags `STD-Machine`, `SIMD-Vector`, `SIMD-Legalize`, `AT-Query`, `AT-Core`, `IR-Build`, `IR-Invariants`, `IR-Determinism`, `IR-Clone`, `Q-Library`, `OPT-Block`, `CFG-Edge`, `MEM-Volatile`, `MEM-Atomic`, `MEM-TLS`, `O-Build`, `O-Visibility`, `O-Linker`, and `I-Language`), and both an accepted and a rejected file for every tag a program can violate, run against the parser and the semantic checks.
    It starts as `tests/conformance`, run by `tests/conformance.py`.
  - Differential testing against `tests/doir_check.py` over that corpus.
- **Verification:** Every tag in Part II has a corpus entry naming it, and every tag a program can violate has both an accepted and a rejected one.
  A lowering that leaves an entity readable below its level is caught by the verifier rather than by a crash in emission.

### Phase 18: Additional Backends (ARM64, WebAssembly, and C)
- **Goal:** Extend both `DOIRcore` and the full `DOIR` compiler beyond x86-64 and Mizu to ARM64, WebAssembly, and portable C output so Chapter 4's measurements cover all target architectures and formats.
- **Deliverables:**
  - **ARM64 JIT & Native Backend:**
    - Apple Silicon macOS `MAP_JIT` and `pthread_jit_write_protect_np` W^X executable memory support in `libfp`.
    - DOIR-source `architectures/architecture.arm64.doir` (including NEON lowering of `std.vector.*` and `f16`/`bf16`), `abis/abi.arm64.aapcs64.doir`, `os/os.macos.doir`, `formats/format.macho.doir`, and `formats/format.universal.doir` producing macOS universal `x86_64` + `arm64` Mach-O bundles over Phase 14's `O-Bundle`, plus plugin-free ARM64 native JIT through `format.jit.doir` + `os.comptime.doir`.
  - **WebAssembly Backend:**
    - DOIR-source `architectures/architecture.wasm.doir` (with Wasm SIMD128 lowering for `std.vector.*`) and `formats/format.wasm.doir` lowering DOIR programs (including `std.os` over WASI) to standalone `.wasm` modules.
  - **Portable C Backend:**
    - DOIR-source `architectures/architecture.c.doir` and `formats/format.c.doir` lowering DOIR programs to portable C99 source compilable with `cc`, `clang`, or `gcc`.
- **Verification:** `doir-core`'s C sample host builds and executes natively on Linux, macOS, and Windows ARM64 with results matching `bin/doir`; the universal Mach-O bundle is accepted by `lipo -info` as `x86_64 arm64` and `lipo -thin` returns each slice byte for byte equal to its thin build; the WebAssembly backend runs the test suite on Node/wasmtime and the C backend compiles cleanly with `cc`/`clang` and matches x86-64 and Mizu outputs.

### Phase 19: Measurement (Chapter 4)
- **Goal:** Turn the design claims into numbers across x86-64, Mizu, ARM64, WebAssembly, and C backends.
- **Deliverables:**
  - The control is the legacy waterfall compiler (`tree/D`), not a new implementation: it compiles the same language through a fixed pass schedule (the one `reference/machine.doir` transcribes), so it differs from this compiler in architecture and in the legacy divergences spec Part III records (`AT-Set`, `C-Valid`).
    Deliverable: the corpus programs both compilers accept and whose result no recorded divergence changes, with their outputs checked equal, and the list of programs left out and why.
  - A second control, the core (Phases 4, 5, 8, 10, 11, 13 and 18): a waterfall like the legacy one, on this code base and the same semantics, so architecture is the only difference between it and this compiler.
  - Wall-clock compile time and peak memory against both controls.
  - Pass count and lines of code per pass, for the query-driven systems written over the store and for the legacy scheduled passes they replace.
  - Output size and quality against the control (including Phase 18's ARM64, WebAssembly, and C backends).
  - Incremental-edit re-run counts: queries re-run after a single declaration change, with and without early cutoff.
    The control has no incremental mode, so its number is a full rebuild.
  - Per-target sharing (`T-Split`): for each multi-target build of Phase 14 and Phase 18, the comptime queries of the shared levels evaluated once versus once per target.
- **Verification:** These numbers decide H2 (demand-driven compile-time folding replaces scheduled passes, so it reduces their number without raising total compile time; the control also folds, but inside its fixed schedule) and H3 (query-driven passes are shorter than the scheduled legacy passes they replace).
  Neither is claimed before the measurement exists.

### Phase 20: Heterogeneous Teaching Language and the Classroom Study (Chapter 7)
- **Goal:** A ChocoPy-level front end over DOIR in which a function can be marked a kernel, plus the instruments for the Spring 2028 class.
- **Deliverables:**
  - A ChocoPy-level front end written as a standalone translator that emits DOIR source (or registers via `compiler.levels.bind_frontend` once `I-Language` + `compiler.builder` land from Phase 15.5b), which the build imports like any other file.
  - Kernel marking lowered to Phase 16's graphics target level — SPIR-V or slang — using Phase 12's `L-Bind` checks/passes and Phase 14's target sets and bridges.
  - The timed backend task (one compiler lowering to two targets in a single build, with a call across them), its rubric, and the matching task in an established infrastructure to serve as the control.
  - A replacement for the byte-emission layer Chapter 5 identified as the principal usability risk: a typed rule DSL for instruction selection in the manner of ISLE, so emitting bytes is not the part students have to learn.
  - Machine-checked verification of the DSL's rules in the manner of Crocus and Alive2, limited to the rule sets small enough to state as SMT obligations.
    It waits for the DSL because hand-written emission code in a machine level is not in a form SMT obligations can be stated over.
- **Open Implementation Questions:**
  - Whether `language "name" { ... }` (`I-Language`, `compiler.levels.bind_frontend`) lands as a JIT-compiled DOIR parser library emitting through `compiler.builder` before Spring 2028 or remains a standalone DOIR-source translator for the first classroom study.
- **Verification:** H1 — novices complete the backend task in DOIR in less time and with fewer errors than in the control.
  The instruments are in place before the class starts; the study is the chapter's results section.

## Deferred (Chapter 8)

Claims with no phase behind them (Principle 9).
Each stays out of the chapters until a phase produces its evidence.

- The aegraph mid-end, SSA-based register allocation and Datalog analyses (`ir-design.md` §5, row 6).
- RVSDG block parameters and results, and OSSA ownership (`ir-design.md` §2, §4.1), until they are written into Part II; Phase 9's pinning workarounds stay until then.
- Foreign-language frontends behind `language "name" { ... }` (`I-Language`, `compiler.levels.bind_frontend`) if deferred past Phase 20; until then a `language` block is an error (Phase 2).
- Per (entity, component type) dependencies (Phase 1), until profiling asks for them.
