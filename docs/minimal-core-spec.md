# Minimal-Core DOIR: Architecture & Interface Specification

> **Guiding Principle:** DOIR is a tiny, data-oriented compiler core where targets, ABIs, object formats, debug info, runtimes, frontends, and even `-O2` are all just imported libraries.

This companion document to [`../doir.spec.md`](../doir.spec.md) and [`../roadmap.md`](../roadmap.md) specifies the concrete ECRS component schema, unified `Demand` engine boundary, Level-0 `compiler.attributes` + `compiler.builder` floor, `[STD-Machine]` (infinite-register Mizu + GPU mapping), `[SIMD-Vector]` / `[SIMD-Legalize]`, `Q-Library` memoized analysis queries, C99 builder/JIT API, and worked pure-DOIR library designs for incremental convergence on `query-prototype` (replacing a clean-slate rewrite on the `minimal-core` branch).

---

## Philosophy

DOIR aims to stay **small, simple, and fast** across five core tenets:

1. **One ECRS store:** If something is stored — syntax, bindings, types, attributes, effects, diagnostics, or lowered IR — it lives in the shared `libECRS` database (`IR-Build`, `AT-Core`).
2. **Libraries over compiler forks:** Targets, ABIs, object formats, OS layers, manglers, frontends, and optimization pipelines are ordinary DOIR libraries composed through levels (`T-Value`, `L-Lower`).
3. **Minimal syntax:** The core language stays at eight declaration forms; control flow, modifiers, and attributes are ordinary function calls rather than special syntax (`B-Inline`, `M-Flag`).
4. **No hidden magic or hidden allocations:** Comptime-to-runtime boundaries (`C-ToRuntime`), memory effects, and heap allocations (`B-Loop`) are explicit.
5. **1-to-1 architecture emitters:** Backend architecture libraries map directly onto hardware instructions and serve as DOIR's inline assembly (`T-Sig`, `REG-Phys`).

An intermediate representation and meta-language where the module is a single Entity-Component-Relation database (`libECRS`), every declaration is constructed through one canonical **Builder Interface** (`compiler.builder`), every value declaration is a **binding** (known at compile time or not), and bindings that survive to runtime are assigned to virtual and physical registers.

## 1. The Irreducible Host Core (~18k–22k Lines of D)

Everything in the host compiler reduces to **six small, policy-free subsystems** in `doir.core.*`, plus thin `QueryDemand` / LSP / CLI wrappers in `doir.*`:

1. **`libECRS` Store + Target-Keyed Schema:** One entity store holding all AST, semantic, lowering, register, emission, and user-attribute components (`E-Remap` via `ecrs.relation.Relates`).
   Target-indexed components (`Alias_τ`, `TypeOf_τ`, `Comptime_τ`, `FieldLayout_τ`, `VirtualRegister_τ`, `PhysicalRegister_τ`, `CodeSpan_τ`) use ordinary static ECRS components for target `0` as a zero-overhead fast path and index extra targets `τ >= 1` lazily via `perTargetComponent!C(τ)` (`T-Split`).
   Comptime values wider than 64 bits (`ComptimeKind.vector`, future aggregates) store `entity = valueType` and `bits = StringId` into `doir.core.strings.Strings` (`bc.interner`), keeping `Comptime` POD across `HostServices`, O(1) hashable for early cutoff, and remapped automatically by `.bin.doir` `LocalTables`.
2. **Canonical Builder (`compiler.builder`) + Parser + `.bin.doir` Codec:** One programmatic builder (`IR-Build`, `IR-Invariants`, `IR-Determinism`, `IR-Clone`) shared identically by the DOIR text parser, `I-Language` frontends (`bind_frontend`), C embedders (`doir_builder_*`), and DOIR passes (`std.meta.builder`), paired with path-hash reparse matching and binary `.bin.doir` serialization.
3. **Unified `Demand`-Parameterized Semantic Engine:** Resolution, structural typing (`S-Struct`, `D-Deduce`, `TF-Memo`, `TF-Overload`), positioned effect logs (`C-Order`, `L-Freeze`), `C-Splice`, semantic `WF-Term` (`Flags.Terminator`), comptime folding, and library-defined memoized queries (`Q-Library`) — written **once** over a thin `Demand` interface:
   ```d
   /// Thin demand abstraction separating zero-overhead DOIRcore (`WaterfallDemand`)
   /// from memoized incremental DOIR (`QueryDemand`) without duplicating compiler logic.
   struct DemandHooks {
       void* context;
       bool function(void* context, EntityId entity, uint target) @nogc nothrow ensureEvaluated;
       void function(void* context, EntityId entity) @nogc nothrow recordRead;
       void function(void* context, EntityId entity, size_t componentId) @nogc nothrow recordWrite;
       EntityId function(void* context, EntityId origin) @nogc nothrow createEntity;
   }
   ```
   - Under `WaterfallDemand` (`P-Core` / `libdoir_core`): `recordRead` / `recordWrite` are `null`, `ensureEvaluated` recurses directly with an active cycle stack (`Q-Cycle`), and `createEntity` allocates straight from `ecrs.context.addEntity`.
   - Under `QueryDemand` (`P-Full` / `libdoir` + LSP): `ensureEvaluated` demands a memoized query entity (Salsa revisions + early cutoff), `recordRead`/`recordWrite` populate `Reads`/`Outputs` (covering both core queries and `Q-Library` queries), and `createEntity` issues deterministic `(queryEntity, sequence)` IDs (`IR-Determinism`).
4. **Execution Layer (Zero Hand-Written Native Encoders, Zero Embedded `.doir` Files):**
   - **Baked-in Mizu VM:** Always present on Linux, macOS, ARM64, and `wasm32-wasi`; provides 256 × 64-bit scalar registers (`x0..x255`), **32 × 128-bit SIMD vector registers (`Registers.v(0..31)` at indices `256..287`, backed by `memory[256..319]`)**, `mizu.vector.*` (`mizu.instructions.vector.{integer, floating}` — 50 stateful-width SIMD instructions parameterized by `vectorElementWidth` via `setElementWidth`: 31 integer/overflow + 19 floating-point), 4 scalar `mizu.instructions.{f16, bf16}` interchange conversions (using `f64` as the single scalar float interchange format), and `libffi` closures (`ffi_closure_alloc` / `ffi_prep_closure_loc`) for trap-safe native `address_of` callbacks on native OSes (`NULL` on WASI).
   - **Plugin-Free DOIR-Source Native JIT (`doir.core.jit_native`):** Compiles functions, `bind_pass` passes, `bind_query` analyses, and `bind_frontend` parsers directly through the active 4-layer DOIR backend (`architecture` + `abi` + `os.comptime` + `format.jit`) into W^X `RX` memory (`compiler.jit_backend`).
   - **Unified C99 ABI:** `libdoir_core` (Mizu JIT + Core JIT + C99 `doir_builder_*` API) and `libdoir` (Full JIT with incremental edits and custom towers) share one `doir_context_t*` handle; embedders supply `std`/backends via disk, `.bin.doir` bytes, or VFS callbacks.
5. **Minimal Flat Backend Skeleton:** Flat CFG lowering (`place_label`, `jump_to`, `jump_to_if`, direct/indirect/strict-`tail` calls, stack slots, `EffectEdge`, `ExtraSuccessor`), `bind_pass` / `OPT-Block` / `bind_query` / `bind_frontend` dispatch, pure-DOIR `compiler_impl.lower_abi` calling-convention lowering (eliminating hardcoded target ABI policy from D), default `assign_registers` (explicit register lists, hardware `alias_registers`, `pin_register`, `clobber_registers`, scalar/float/vector classes) writing `PhysicalRegister_τ`, and `place_sections` writing `CodeSpan_τ`.
6. **Level-0 Direct ECRS + Builder + Section Floor (`compiler.*`):** `compiler.attributes`, `compiler.builder`, `compiler.levels`, `compiler.sections`/`emit`/`relocate`, and `compiler.build.*` — reachable from Level 1 (`L-Mono`) and `std`-free builds alike.

---

## 2. Reserved Pinned ECRS Attribute IDs & Lifecycle (`AT-Core`)

Every core compiler component lives at Level 0 (`compiler.attributes.core`, aliased as `std.meta.core` so Level-1 formats and `std`-free builds share one schema without violating `L-Mono`) and carries a reserved positive attribute ID (`AT-Id`, pinned via `compiler.attributes.set_attribute_id`). User-defined attributes auto-allocate starting at ID `64`. Target-keyed components automatically index the active target `τ = compiler.attributes.active_target()`, and `compiler.field_of(value, field)` projects fields out of comptime aggregates without touching memory (`MEM-Escape`).

| ID | Pinned Type Path (`compiler.attributes.core.*` / `std.meta.core.*`) | Available From | Mutability | Target-Keyed | Payload Fields | Primary Consumers |
| --- | --- | --- | --- | --- | --- | --- |
| `1` | `location` (`std.meta.source_location.location`) | Parse / Builder | Builder/Annot | No | `{ file: byte_pointer, byte_start: pointer_sized, byte_end: pointer_sized }` | Diagnostics, LSP, DWARF `.debug_line` |
| `2` | `flags` | Parse / Builder | Builder/Mods | No | `{ bits: u64 }` (`compiler.attributes.flag_bits`: `export_flag`, `internal_flag`, `terminator`, `vector`, `packed_flag`, `union_flag`, `integer`, `signed_flag`, `float_flag`, `bfloat_flag`, `read_only`, `inline_flag`, `tail_flag`, …) | `WF-Term`, `lower_defers`, SIMD, ELF visibility, passes |
| `3` | `name` | Parse / Builder | Read | No | `{ text: byte_pointer }` | Reflection, DWARF `DW_AT_name`, mangling |
| `4` | `symbol_name` | Ascent | R/W (`M-Freeze`) | No | `{ text: byte_pointer }` | Formats, FFI, linking |
| `5` | `parent` | Parse / Builder | Read (via Builder) | No | `{ block: entity }` | Scope/AST walks, `lower_defers` |
| `6` | `block` | Parse / Builder | Read (via Builder) | No | `{ count: pointer_sized }` (+ `builder.statement_at`) | Passes, `lower_defers`, `OPT-Block` |
| `7` | `type_of` | Sema (on demand) | Read | Yes (`τ`) | `{ type_entity: entity }` | All passes, DWARF, GC stackmaps |
| `8` | `type_definition` | Sema (on demand) | Read | No | `{ size_bits, alignment_bits, stride_bits, unique_discriminator: u64 }` | Layout, ABI, DWARF type DIEs |
| `9` | `pointer_information` | Sema (on demand) | Read | No | `{ kind: byte (0=pointer, 1=array, 2=function_pointer, 3=vector), pointee: entity, element_count: pointer_sized }` | Reflection, `array(T, 0)`, `vector(T, N)`, DWARF, GC tracing |
| `10` | `call_information` | Parse / Sema | Read (via Builder) | No | `{ callee: entity, argument_count: pointer_sized }` | Passes, `lower_defers`, sanitizers |
| `11` | `function_signature` | Parse / Sema | Read (via Builder) | No | `{ parameter_count: pointer_sized, return_type: entity }` | ABI, DWARF `DW_TAG_subprogram`, FFI |
| `12` | `comptime_value` | Sema / Fold | Read | Yes (`τ`) | `{ kind: byte, bits: u64, entity_reference: entity }` | Constant propagation, `OPT-Block` |
| `13` | `lowered_from` | Flat lowering | Read | Lowered IR | `{ source: entity, role: byte }` | DWARF provenance, diagnostics |
| `14` | `effect_edge` | Flat lowering | Read | Lowered IR | `{ previous: entity, kind: byte }` | Dead-code elimination, hoisting, `volatile`/atomic/bridge ordering |
| `15` | `extra_successor` | Pre-register-allocation | R/W (via Builder) | Lowered IR | `{ count: pointer_sized }` (+ `builder.add_extra_successor` / `extra_successor_at`) | `CFG-Edge`: zero-cost exception landing pads, coroutines |
| `16` | `physical_register` | Post-register-allocation | Read | Yes (`τ`) | `{ kind: byte (0=register, 1=spill_slot), register_index: u32, frame_offset: i32 }` | DWARF variable locations, precise GC stackmaps |
| `17` | `code_span` | Post-placement | Read | Yes (`τ`) | `{ section: compiler.section, start_offset: pointer_sized, end_offset: pointer_sized }` | DWARF `.debug_line`/`.debug_info`, `.eh_frame`, GC stackmaps, `.gcc_except_table` |
| `18` | `block_passes` | Ascent | R/W (`M-Freeze`) | No | `{ pass_names: byte_pointer }` | `OPT-Block` per-block optimization dispatch |
| `19` | `linker_metadata` | Ascent | R/W (`M-Freeze`) | No | `{ binding: byte (0=default, 1=weak), visibility: byte (0=default, 1=hidden, 2=protected), section_group: byte_pointer, symbol_version: byte_pointer, initialization_priority: i32, custom_section: compiler.section }` | `O-Visibility` / `O-Linker`: weak, custom sections, COMDAT, `.init_array`/`.fini_array`, mixed-C `.o` |
| `20` | `exception_personality` | Ascent | R/W (`M-Freeze`) | No | `{ personality_function: entity }` | `.eh_frame` CIE personality routine for zero-cost exceptions |
| `21` | `field_layout` | Sema (`S-Field`) | Read | Yes (`τ`) | `{ offset_bits: pointer_sized }` | `std.meta.types.field_offset_bits`, `field_pointer`, DWARF `DW_AT_data_member_location` |

*IDs `22..63` are reserved for future core components.
Reading a post-register-allocation or post-placement component before that stage has run returns absent (`has == 0`); mutating a read-only component or a frozen level produces an `M-Freeze` diagnostic.
For pinned core IDs `1..21`, `compiler.attributes.get(target, id)` returns a zero-allocation POD virtual handle (`ComptimeKind.coreAttribute`, `{ entity: target, bits: id | (τ << 32) }`) and `compiler.field_of` reads directly from `libECRS`; user-defined struct attributes (`id >= 64`) store a `RelatesEach` `ComptimeAggregate` so `entity`-typed fields remap under `E-Remap` without entering comptime memory (`MEM-Escape`).*

---

## 3. Level-0 Direct ECRS (`compiler.attributes`) & Canonical Builder (`compiler.builder`)

Both namespaces live at Level 0 (`reference/compiler.doir`) so **Level-1 formats/backends**, **`std`-free builds**, **`I-Language` frontends**, **C embedders**, and **`std` libraries** (`std.attributes` / `std.meta.builder`) all share one zero-duplication substrate without violating `L-Mono`:

```rust
// Direct ECRS access & flat-slice queries (`AT-Type`, `AT-Query`, `AT-Core`)
compiler.attributes : namespace = {
    id_of_type       : (attribute_type: entity) -> pointer_sized
    id_of_name       : (name: byte_pointer) -> pointer_sized
    set_attribute_id : (attribute_type: entity, attribute_id: pointer_sized) -> entity
    has              : (target: entity, attribute_id: pointer_sized) -> bit
    mark             : (target: entity, attribute_id: pointer_sized) -> entity
    set              : (T: deduced type, target: entity, attribute_id: pointer_sized, value: T) -> T
    get              : (target: entity, attribute_id: pointer_sized) -> _
    query_count      : (scope: entity, attribute_id: pointer_sized) -> pointer_sized
    query_at         : (scope: entity, attribute_id: pointer_sized, index: pointer_sized) -> entity
    active_target    : () -> pointer_sized
    // Plus `flag_bits`, `pointer_kind`, `core.*` (IDs 1..21), `compiler.field_of`, `compiler.retype_string`, `compiler.handle_equal`
}

// Canonical programmatic IR builder covering all 8 declaration forms (`IR-Build`, `IR-Invariants`, `IR-Clone`, `CFG-Edge`)
compiler.builder : namespace = {
    // Scopes, types, functions, fields, and aliases
    create_block            : (parent: entity, insert_before: entity, name: byte_pointer) -> entity
    create_namespace        : (parent: entity, insert_before: entity, name: byte_pointer) -> entity
    create_type             : (parent: entity, insert_before: entity, name: byte_pointer) -> entity
    create_function_type    : (parent: entity, insert_before: entity, name: byte_pointer, return_type: entity) -> entity
    create_parameter        : (function_type: entity, name: byte_pointer, parameter_type: entity) -> entity
    create_function         : (parent: entity, insert_before: entity, name: byte_pointer, function_type: entity) -> entity
    create_valueless        : (parent: entity, insert_before: entity, name: byte_pointer, declaration_type: entity) -> entity
    create_alias            : (parent: entity, insert_before: entity, name: byte_pointer, target: entity) -> entity
    // Values, calls, signatures, and arguments
    create_integer_constant : (block: entity, insert_before: entity, type_entity: entity, bits: u64) -> entity
    create_float_constant   : (block: entity, insert_before: entity, type_entity: entity, bits: u64) -> entity
    create_byte_constant    : (block: entity, insert_before: entity, type_entity: entity, data: byte_pointer, length: pointer_sized) -> entity
    create_entity_constant  : (block: entity, insert_before: entity, type_entity: entity, value: entity) -> entity
    create_call             : (block: entity, insert_before: entity, result_type: entity, callee: entity) -> entity
    append_argument         : (call: entity, argument: entity) -> entity
    clear_arguments         : (call: entity) -> entity
    clear_parameters        : (function_type: entity) -> entity
    append_parameter        : (function_type: entity, parameter: entity) -> entity
    set_return_type         : (function_type: entity, return_type: entity) -> entity
    array_type              : (element_type: entity, count: pointer_sized) -> entity
    // Indexed inspection, deep block cloning, rewriting, flags, provenance, and CFG edges
    statement_at            : (block: entity, index: pointer_sized) -> entity
    argument_at             : (call: entity, index: pointer_sized) -> entity
    parameter_at            : (function_type: entity, index: pointer_sized) -> entity
    clone_block             : (source_block: entity, target_parent: entity, insert_before: entity) -> entity
    replace_callee          : (call: entity, new_callee: entity) -> entity
    replace_argument        : (call: entity, index: pointer_sized, new_argument: entity) -> entity
    replace_uses            : (old_entity: entity, new_entity: entity) -> pointer_sized
    move_statement          : (statement: entity, target_block: entity, insert_before: entity) -> bit
    remove_statement        : (block: entity, statement: entity) -> bit
    apply_flag              : (target: entity, flag_bit: u64) -> entity
    set_source_location     : (target: entity, file: byte_pointer, byte_start: pointer_sized, byte_end: pointer_sized) -> entity
    set_lowered_from        : (target: entity, source: entity, role: byte) -> entity
    add_extra_successor     : (statement: entity, target_label: label) -> entity
    extra_successor_at      : (statement: entity, index: pointer_sized) -> label
}
```

### Builder Invariants (`IR-Invariants`, `IR-Determinism`)
- **Atomic `WF-Par`:** Every `create_*`, `move_statement`, `remove_statement`, and `clone_block` keeps `Parent` and `Block`/`FunctionInputs` bijectively synchronized.
- **Order keys (`C-Order`):** Inserting before `insert_before` (or appending when `insert_before == invalid_entity`) assigns a fresh order key between neighbours without shifting unrelated entities.
- **Freeze & query safety (`M-Freeze`, `Q-Library`):** Builder mutations against frozen/lower levels, or inside pure `bind_query` / `check` functions, fail with a diagnostic.
- **C99 mirror (`libdoir_core` / `libdoir`):** `doir_builder_*` C functions map 1-to-1 onto `compiler.builder.*`, letting C/C++/Rust/Python frontends emit DOIR directly into a `doir_context_t*` without generating source text.

### Performance Invariant
Because `bind_pass`, `bind_query`, and `bind_frontend` functions are JIT-compiled to native machine code (`L-Bind`, `H-Host`), calling `compiler.attributes.query_count` + `query_at` and `compiler.builder.*` compiles to direct native calls indexing `libECRS`'s dense component arrays with **zero heap allocation and zero per-entity boxing**.

---

## 4. `std`'s Abstract Machine (`STD-Machine`), SIMD (`SIMD-Vector`), & GPU Target Mapping

- **Core DOIR vs `std` DOIR:** Core DOIR itself has no intrinsic abstract machine or runtime semantics — a build without `std` defines whatever primitives its levels supply (`H-Boot`). To make portable libraries and programs meaningful, **`std` DOIR defines infinite-register Mizu as its formal abstract machine (`STD-Machine`)**:
  - Unbounded SSA scalar values (`u1`, `u8`..`u64`, `i8`..`i64`, `f16`, `bf16`, `f32`, `f64`, with `f64` as Mizu's single scalar float interchange format) and fixed-width vector values `std.types.vector(element_type, lane_count)` (`lane_count ∈ {2, 3, 4, 8, 16, 32, 64}`),
  - Flat byte-addressed memory with stack frames (`MEM-Stack`), heap (`MEM-Heap`), static storage (`MEM-Static`), thread-local storage (`MEM-TLS`), volatile accesses (`MEM-Volatile`), and C11 atomics (`MEM-Atomic`),
  - Structured control flow (`std.if`, `std.while`, `std.for`, `std.defer`) lowering onto flat CFG labels, jumps, direct/indirect/tail calls, and `extra_successor` edges, plus OS threads/channels (`std.os.threads`, Mizu `parallel`).
- **Concrete Mizu SIMD Architecture (`DOIR/mizu`, Implemented & Verified):**
  - Concrete Mizu provides **32 × 128-bit vector registers** (`Registers.v(0..31)` at indices `256..287`, disjoint from scalar `0..255`, backed by `memory[256..319]`) and the `mizu.vector.*` namespace (`mizu.instructions.vector.{integer, floating}` — 50 stateful-width instructions parameterized by `environment.vectorElementWidth` via `setElementWidth`: 31 integer/memory/lane/shuffle/bitmask/bitwise/wrapping/shift/`setIf*`/`*WouldOverflow*` ops and 19 `f32`/`f64`/`f16`/`bf16` arithmetic, FMA, `squareRootFloat`, `maxFloat`/`minFloat`, `setIf*Float`, saturating int↔float conversion, `f32↔f64`, and `f16`/`bf16` promote/pack ops with zero CISC micro-kernels, plus 4 scalar `f16`/`bf16` `f64`-interchange ops).
  - Portable `std.vector.*` (32 operations, with single-table `shuffle_bytes(table, indices)` writing zero when index `>= byte_size` or bit 7 is set, and `vec3` layout using spec size `3 * size(T)` with power-of-two alignment `min(nextPow2(size), 128b)`) lowers directly to `mizu.vector.*` on Mizu, to universal x86-64 SSE2 plus opt-in comptime feature flags (`SSSE3`/`SSE4.1`/`AVX2`/`FMA`/`F16C`) on x86-64, to NEON on ARM64, to `vec2`/`vec3`/`vec4` on SPIR-V/WGSL, and to lane-wise loops in `std/standard.emulated.doir` on targets without SIMD hardware (`SIMD-Legalize`).
- **GPU Target Mapping (SPIR-V / Vulkan, Metal, CUDA PTX, WebGPU WGSL):**
  - GPUs map cleanly as a **checked structured subset + extension level** over `std`'s abstract machine without adding any GPU-specific concepts to the host D core (`T-Device`):
    - **1-to-1 match:** SSA values, `f16`/`bf16`/`f32`/`f64`, `vec2`/`vec3`/`vec4` (`std.types.vector`), FMA, atomics, and structured `std.if`/`std.while`/`std.for` (lowering directly to SPIR-V structured merge headers before CFG flattening).
    - **Checked out at ascent (`L-Sema` `compiler.levels.check`):** recursion, function pointers / indirect calls, `std.os` / heap / dynamic libraries, raw cross-address-space pointer casts, and unstructured irreducible `jump_to`.
    - **Added by GPU libraries & attributes:** address-space attributes (`storage`, `uniform`, `workgroup`, `private`), thread/workgroup builtins & barrier intrinsics, and host-to-device grid dispatch through `T-Bridge` (`compiler_impl.bridges.spirv.call` + `compiler_impl.export_entry`).

---

## 5. Worked Pure-DOIR Library Designs (Zero Core Compiler Bloat)

### 5.1 Build Script Importing `std/optimize.doir` (`O-Build`, `OPT-Block`, `L-Scan`)

```rust
// build.doir — pure comptime build orchestrator (no root runtime terminator required; WF-Arg respected)
optimize_path : std.null_terminated_string = "std/optimize.doir"
_ : std.pointer_sized = std.import(optimize_path)
target_path : std.null_terminated_string = "targets/linux_x86_64.doir"
_ : std.pointer_sized = std.import(target_path)

_ : compiler.level = compiler.levels.lower_to(std.level, linux.x86_64, optimize.pipelines.standard)

application_source : compiler.byte_pointer = "src/application.doir"
application_output : compiler.byte_pointer = "out/application"
library_source     : compiler.byte_pointer = "src/library.doir"
shared_output      : compiler.byte_pointer = "out/liblibrary.so"
object_output      : compiler.byte_pointer = "out/library.o"
module_output      : compiler.byte_pointer = "out/library.bin.doir"

_ : compiler.pointer_sized = compiler.build.executable(application_source, linux.x86_64, application_output)
_ : compiler.pointer_sized = compiler.build.native_library(library_source, linux.x86_64, shared_output)
_ : compiler.pointer_sized = compiler.build.object_file(library_source, linux.x86_64, object_output)
_ : compiler.pointer_sized = compiler.build.module(library_source, module_output)
```

### 5.2 Library-Defined Memoized Query (`Q-Library`) + Block-Level Pass (`OPT-Block`)

```rust
// Pure memoized analysis query: reads ECRS via compiler.attributes, automatically cached & invalidated by QueryDemand
pure_call_count : (target_block: compiler.entity) -> std.pointer_sized = {
    // Walks statements via std.meta.builder.statement_at & compiler.attributes.has(..., core.id_call_information)
    // Under QueryDemand, all ECRS reads are recorded in Reads and early cutoff fires on equal counts.
    _ : _ = std.return(count)
}
query_name : compiler.byte_pointer = "linear_algebra.pure_call_count"
_ : _ = compiler.levels.bind_query(pure_call_count, query_name)

// Block-level optimization pass consuming the memoized query and rewriting via std.meta.builder
fuse_multiply_add : (target_block: compiler.entity) -> void = {
    _ : std.pointer_sized = pure_call_count(target_block)
    // Match add(multiply(a, b), c) -> fused_multiply_add(a, b, c) via std.meta.builder.create_call / replace_uses / remove_statement
    _ : _ = std.return(std.nothing)
}
pass_name : compiler.byte_pointer = "linear_algebra.fuse_multiply_add"
_ : _ = compiler.levels.bind_pass(fuse_multiply_add, pass_name)

optimize_block_t : type = (target_block: block) -> block
_ : type = std.types.always_comptime(optimize_block_t)
_ : type = std.functions.always_inline(optimize_block_t)
export optimize_block : optimize_block_t = {
    passes : std.meta.core.block_passes = std.meta.core.block_passes(pass_name)
    _      : std.meta.core.block_passes = std.attributes.set(target_block, std.meta.core.block_passes, passes)
    _      : _ = std.return(target_block)
}
```

### 5.3 Foreign-Language Frontend as a DOIR Library (`I-Language` + `compiler.builder`)

```rust
// Inside expression_language.doir — embeds a tiny infix expression DSL with zero compiler changes
parse_expression_language : (source: std.null_terminated_string, length: std.pointer_sized, target_block: compiler.entity, insert_before: compiler.entity) -> void = {
    // Parse `source[0..length]` and emit SSA bindings/calls directly into `target_block` via `std.meta.builder.create_integer_constant` / `create_call` / `set_source_location`.
    _ : _ = std.return(std.nothing)
}
language_name : compiler.byte_pointer = "expression"
_ : _ = compiler.levels.bind_frontend(parse_expression_language, language_name)
```

### 5.4 `lower_defers` as a Pure DOIR `bind_pass` (`std/standard.passes.doir`, `B-Defer`, `WF-Term`, `IR-Clone`)

Implemented directly in [`../std/standard.passes.doir`](../std/standard.passes.doir):
1. Walks each function's block tree via `std.meta.member_count` + `std.meta.builder.statement_at`, keeping the lexical stack of active `defer` statements as ECRS attributes (`defer_link` attached to each removed `std.defer` call entity — never storing `entity` handles in stack/heap memory so `MEM-Escape` and `E-Remap` stay 100% sound).
2. On `std.defer(cleanup)`, attaches `defer_link(cleanup, head, current_block)` to the call entity, removes it via `std.meta.builder.remove_statement`, and continues with `head = statement`.
3. On any call `terminator` carrying `Flags.Terminator` or `Flags.Tail` (`compiler.attributes.flag_bits`):
   - `block_result`: splices `_ : void = std.run_block(cloned_cleanup)` (via `std.meta.builder.clone_block` + `create_call`) in LIFO order for the current block only.
   - `jump_to(target_label)`: splices LIFO clones for every active block strictly inside `parent(target_label)`.
   - All other terminators (`return`, `tail`, `halt`, `exit`, custom `mark_terminator`): splices LIFO clones across all active enclosing scopes inner-to-outer immediately before `terminator`.

### 5.5 Stackless Coroutines (100% Pure DOIR Library)

- Defines attribute `coroutines.asynchronous` + `coroutines.yield(value)` marker and binds `coroutines.lower` via `compiler.levels.bind_pass`.
- Queries functions carrying `coroutines.asynchronous` (`compiler.attributes.query_count`/`query_at`), synthesizes a frame struct (`compiler.builder.create_type` + `create_valueless` fields for `{ state, live_locals... }`) and a `resume(frame_pointer)` function (`compiler.builder.create_function`), and rewrites suspend points using `std.place_label` / `std.jump_to` — zero compiler core hooks.

### 5.6 Precise Stackmap Garbage Collector & Zero-Cost Exceptions (100% Pure DOIR Libraries Over Level-0 `compiler.attributes`)

- **Precise Stackmap Garbage Collector:**
  - Tags traced pointer types with `garbage_collector.traced`; optional `garbage_collector.write_barriers` `bind_pass` rewrites `std.pointers.store` via `compiler.builder`.
  - Post-placement writer queries `compiler.attributes` for calls carrying `code_span` (ID `17`, giving exact return program counter `end_offset`) + live bindings whose `type_of` carries `garbage_collector.traced`, reads `physical_register` (ID `16`, exact hardware register or `[rbp + offset]`), and writes `.doir.stackmaps` via `compiler.sections`.
- **Zero-Cost Exceptions (Itanium `.gcc_except_table` + `.eh_frame`):**
  - `exceptions.lower_try` `bind_pass` attaches `extra_successor(landing_pad)` (ID `15`, `CFG-Edge`) + `exceptions.catch_information` to throwable calls and `exception_personality` (ID `20`) to functions.
  - `format.elf_dwarf.doir` (at Level 1!) queries `compiler.attributes` directly (`L-Mono`-clean!) for `exception_personality`, `location`, `code_span`, and `physical_register` to emit `.eh_frame` (with CIE personality pointer) and full DWARF v4.
  - The exception library queries `exceptions.catch_information` + `code_span` via `compiler.attributes` and writes `.gcc_except_table` via `compiler.sections`.

---

## 6. Verification Gates per Slice

Every merged slice in [`../roadmap.md`](../roadmap.md) Phase 15.5 must keep the full stack green:
1. `python3 tools/sync_shared.py --check`
2. `uv run DOIR/tools/doir_doc.py --check`
3. `PATH="/home/j/Dev/Packages/ldc/build/install/bin:$PATH" python3 tools/test_all.py --wasi`
4. `python3 DOIR/core/tests/jit_budget.py` and `DOIR/bin/doir-simulate`
5. Wave-boundary SLOC tracking of the irreducible compiler core separately from LSP, generated `tables.d`, printer/formatter, C99 `capi`, and docstrings so core bloat never creeps back in.
