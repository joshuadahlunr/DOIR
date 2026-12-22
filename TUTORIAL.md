# DOIR Tutorial

DOIR (Data-Oriented Intermediate Representation) is a small, staged systems language and compiler substrate where targets, ABIs, object formats, debug info, optimizers, and frontends are ordinary imported libraries.
This tutorial walks through DOIR's philosophy, core semantics, common learner pitfalls, low-level features, and opt-in standard libraries with concise examples.

---

## Philosophy

DOIR is designed to be **small, simple, and fast**:

- **Everything lives in the ECRS.**
  Source files, CSTs, AST declarations, semantic facts, query memos, dependencies, diagnostics, and lowering IR live in one `ecrs.context.Context` rather than parallel trees.
- **Libraries, not compiler forks.**
  Targets, ISAs, ABIs, object formats, debug info, OS bindings, runtimes, frontends, and optimization passes are ordinary imported DOIR libraries.
- **Eight declaration forms; everything else is a function.**
  Control flow (`std.if`, `std.while`, `std.for`), modifiers, attributes, and symbol/section metadata are ordinary calls rather than special syntax or keywords.
- **No hidden magic or hidden allocations.**
  Stage crossings (`std.comptime_to_runtime`), memory effects, and heap allocations (`std.collect_while`, `std.fat_pointers`) are explicit.
- **1-to-1 backend architecture files are inline assembly.**
  Low-level machine emitters live directly in architecture libraries with explicit register and clobber contracts instead of a separate inline-assembly mini-language.

---

## 0. Building, Running, and Inspecting DOIR

Build the release compiler from the `DOIR/` root (LDC is required):

```sh
dub build --config=doir --compiler=ldc2 --build=release
```

Compile a program for the host target (defaulting to Linux x86-64 ELF) and run it:

```sh
./bin/doir hello.doir
./program.elf
```

Run a compiled Mizu bytecode program directly on the baked-in VM:

```sh
./bin/doir run program.mizu
```

### Everyday CLI flags

- `--emit-ir [symbol]` — prints the post-comptime, post-specialization, post-lowering IR as readable DOIR (pass a symbol name to inspect one function, or omit it to inspect the whole lowered module).
- `--trace-comptime` — prints the full compile-time evaluation and specialization call stack when an assertion (`DG-Assert`), folding error, or specialization error occurs.
- `--verify-passes` — verifies structural ECRS invariants (`IR-Invariants`, `T-Legal`) after every lowering pass.
- `--comptime-host=auto|jit|mizu` — selects the compile-time execution engine (`auto` starts on Mizu and promotes hot functions to native x64 JIT while guaranteeing bit-for-bit `H-Det` determinism).
- `--no-cache` — bypasses `.bin.doir` module caches.
- `doir format <file>` / `doir print <file>` / `doir lsp` — canonical formatter, AST printer, and Language Server Protocol daemon.

---

## 1. Syntax, Eight Declaration Forms, and Visibility

Every statement in DOIR is a single static assignment (`SSA`) declaration of the form `name : type = value`, or a valueless declaration `name : type` (used for struct fields and external prototypes).
Call arguments must always be named bindings (`WF-Arg`) — there are no nested calls or infix operators in raw DOIR, which keeps the core IR uniform and trivial to transform.

```doir
// Line comments start with `//` or `#` (hashbangs work out of the box).
/* Block comments /* nest cleanly */ so commenting out code never breaks. */

// Integer literals support `_` separators, `0x` hex, `0b` binary, and `0o` octal (`010` is rejected).
magic : std.u64 = 0xDEAD_BEEF
perms : std.u32 = 0o755
neg   : std.i32 = -42

// Struct type: fields are valueless declarations.
point : type = {
	x : std.i64
	y : std.i64
}

// Function: `}` terminates blocks directly with no trailing `;` or newline needed.
add_one : (n: std.i64) -> std.i64 = {
	one_c : std.i64 = 1
	one : std.i64 = std.comptime_to_runtime(one_c)
	out : std.i64 = std.integer.add(n, one)
	_ : _ = std.return(out)
}

// Single-line blocks work cleanly because `}` acts as a context-free terminator.
zero_fn : () -> std.i64 = { z : std.i64 = 0 ; z_rt : std.i64 = std.comptime_to_runtime(z) ; _ : _ = std.return(z_rt) }
```

### Identifiers vs. paths

A declaration left-hand side is always a single `Identifier` (or a quoted identifier `%"..."`), whereas references, types, and callees are dot-separated `Path`s (`std.integer.add`).
Built-in words like `type`, `namespace`, `alias`, `block`, `void`, and `pack` are not reserved keywords globally, keeping the grammar minimal.

### Raw strings and embedded `language` blocks

Raw strings use `""" ... """` with no escape processing.
Embedded foreign-language blocks (`I-Language`) support both braced `{ ... }` delimiters and the same raw `""" ... """` delimiter when the embedded source contains unbalanced braces:

```doir
msg : std.null_terminated_string = """no \n escapes here"""

// Raw delimiter lets foreign code contain literal unbalanced `{` or `}` safely.
_ : _ = language "my_dsl" """
	emit("closing brace } inside raw language block")
"""
```

### Visibility: `export` and `internal`

Top-level declarations without `export` are private to their file.
Marking a namespace `export` propagates visibility recursively to its children (`I-ExportNS`).
Use the peer prefix `internal` to opt a specific declaration or nested namespace subtree back out of enclosing `export` propagation (an inner `export` can re-enable visibility for a child inside an `internal` namespace):

```doir
export math : namespace = {
	// Public: exported by enclosing `export math`.
	scale : std.u64 = 4

	// Private helper: hidden from importers despite living inside `export math`.
	internal scratch_shift : std.u64 = 2

	// Private subtree: everything inside stays hidden unless explicitly marked `export`.
	internal detail : namespace = {
		helper_val : std.u64 = 99
		export public_tag : std.u64 = 1
	}
}
```

---

## 2. Staging: Comptime vs. Runtime (`comptime_to_runtime`)

One of DOIR's most important rules is that **stage crossings are always explicit**.
Every literal (`1`, `3.14`, `"hello"`) is a compile-time (`Comptime`) value (`C-Constant`).
Using a comptime binding directly as an operand to emitted runtime code is an error (`WF-ToRuntime`):

```doir
// WRONG: `one` is Comptime while `x` is runtime -> `WF-ToRuntime` error!
bad_inc : (x: std.u64) -> std.u64 = {
	one : std.u64 = 1
	out : std.u64 = std.integer.add(x, one)
	_ : _ = std.return(out)
}

// RIGHT: explicitly cross from comptime to runtime with `std.comptime_to_runtime`.
good_inc : (x: std.u64) -> std.u64 = {
	one_c : std.u64 = 1
	one : std.u64 = std.comptime_to_runtime(one_c)
	out : std.u64 = std.integer.add(x, one)
	_ : _ = std.return(out)
}
```

### Writing dual-stage functions with `comptime_to_runtime_if_needed`

Functions in DOIR can be called **both** at compile time (folded when all arguments are comptime) **and** at runtime (emitted when any argument is runtime).
However, `std.comptime_to_runtime(v)` requires its argument to be comptime when emitted and acts as a no-op during comptime folding; if you write a generic or dual-stage helper that combines a parameter `x` (which might be comptime or runtime depending on the caller) with a local constant `k`:

- During **comptime folding**, `std.is_comptime_evaluation()` is `1`, so `k` should remain comptime.
- During **runtime emission**, `std.is_comptime_evaluation()` is `0`, so `k` must cross to runtime.

`std.comptime_to_runtime_if_needed(k)` handles this idiomatically in one line:

```doir
// Works identically whether called with a comptime constant or a runtime value!
double_plus_one : (x: std.u64) -> std.u64 = {
	one_c : std.u64 = 1
	two_c : std.u64 = 2
	one : std.u64 = std.comptime_to_runtime_if_needed(one_c)
	two : std.u64 = std.comptime_to_runtime_if_needed(two_c)
	doubled : std.u64 = std.integer.multiply(x, two)
	out : std.u64 = std.integer.add(doubled, one)
	_ : _ = std.return(out)
}

// Folded at compile time:
folded : std.u64 = double_plus_one(magic)

// Emitted at runtime when given a runtime argument:
run_double : (v: std.u64) -> std.u64 = {
	res : std.u64 = double_plus_one(v)
	_ : _ = std.return(res)
}
```

Use `std.is_comptime_evaluation()` directly with `std.if(...)` whenever you want entirely different algorithms for comptime vs. runtime (`C-Splice` discards the untaken branch completely without typechecking it).
Use `std.compiles(probe_block)` to test whether a block compiles cleanly under the active target and specialization bindings (`C-Compiles`).

### Controlling specialization and folding

- `std.types.always_comptime(fn_t)` — every call through `fn_t` must fold at compile time (and values of an `always_comptime` type never exist at runtime).
- `std.types.never_comptime(fn_t)` — calls through `fn_t` are never folded away even when given constant inputs (used for side-effecting runtime primitives and emitters).
- `std.functions.always_inline(fn_t)` — splices the callee body directly into the caller's scope before stage selection (`C-Inline`), so `std.is_comptime_evaluation()` inside the body reflects the caller's stage.
- String literals live in read-only comptime memory and cannot cross directly via `std.comptime_to_runtime` (`MEM-Escape`); place them in static storage first with `std.static.allocate_read_only(lit)` and then convert that static pointer to runtime.

---

## 3. Types, Memoization, `distinct_copy`, and Shared Function Types

Numeric types live directly in `std.*` (`std.u1`, `std.u8`, `std.u16`, `std.u32`, `std.u64`, `std.u128`, `std.i8`, `std.i16`, `std.i32`, `std.i64`, `std.i128`, `std.f16`, `std.bf16`, `std.f32`, `std.f64`, `std.f80`, `std.pointer_sized`, `std.pointer_difference`, `std.byte`, `std.byte_pointer`, `std.null_terminated_string`).
Numeric queries, limits, target availability probes, and width/float conversions live in `std.numbers.*` (`widen`, `truncate`, `float_convert`, `min_value`, `max_value`, `is_signed`, `integer_available`, `float_available`).

### Type constructors are memoized (`TF-Memo`)

Calling any type former — built-in (`std.types.pointer`, `std.types.array`, `std.types.vector`, `std.types.function_pointer`) or user-defined — with the same arguments returns the **exact same type entity**, not a fresh copy:

```doir
p1 : type = std.types.pointer(std.u32)
p2 : type = std.types.pointer(std.u32)
// `p1` and `p2` are the exact same ECRS entity (`std.types.is_same_type(p1, p2) == 1`).

pair_of : (T: type) -> type = {
	res : type = {
		first : T
		second : T
	}
	_ : _ = std.return(res)
}

a_pair : type = pair_of(std.i64)
b_pair : type = pair_of(std.i64)
// `a_pair` and `b_pair` are the exact same memoized entity!
```

Because `a_pair` and `b_pair` are one entity, attaching an attribute or modifier to `a_pair` is immediately visible on `b_pair` too!

### Nominal isolation with `std.types.distinct_copy`

Whenever you want a structurally identical type that is **distinct** — with its own identity for `S-Struct` type checking, `C-Specialize` keys, attributes, or modifiers — call `std.types.distinct_copy(T)`:

```doir
meters  : type = std.types.distinct_copy(std.f64)
seconds : type = std.types.distinct_copy(std.f64)
// `meters` and `seconds` have identical layout to `std.f64`, but cannot be mixed accidentally.
```

### Learner pitfall: shared function types and modifiers

Modifiers such as `std.functions.always_inline`, `std.functions.never_inline`, `std.functions.set_abi`, `std.functions.mark_naked`, and `std.types.always_comptime` attach flags to a **function type entity**, not to a single function body.
If two functions share a named function type `unary_t`, modifying `unary_t` affects **both** functions:

```doir
unary_t : type = (x: std.u64) -> std.u64

// Creating an isolated copy keeps `inline_unary_t` from mutating `unary_t`!
inline_unary_t : type = std.types.distinct_copy(unary_t)
_ : type = std.functions.always_inline(inline_unary_t)

// Ordinary out-of-line function:
normal_fn : unary_t = { _ : _ = std.return(x) }

// Always-inlined function (does not alter `normal_fn`):
fast_fn : inline_unary_t = { _ : _ = std.return(x) }
```

By contrast, linker/symbol properties (`std.symbols.set_symbol_name`, `set_weak`, `set_visibility`, `set_section`, `mark_no_unwind`) attach directly to individual declarations or namespaces rather than to function types.

---

## 4. Value Semantics, `std.move`, and Value Projection

DOIR forbids implicit value copies (`V-NoImplicitCopy`): writing `y : std.u64 = x` when `x` is another binding is a compile error.
Choose explicitly among three operations:

- `y : alias = x` — transparent second name for the same SSA binding (zero cost, no copy).
- `y : std.u64 = std.copy(x)` — duplicates the value into a new SSA binding (`T` is deduced from `x`); `x` stays live.
- `y : std.u64 = std.move(x)` — duplicates the value and ends `x`'s lifetime along all subsequent reachable control-flow paths (`V-Move`).

`V-Move` is checked with **CFG-aware forward may-be-moved dataflow**:
- Moving `x` inside the `then` branch of `std.if` leaves `x` valid in the mutually exclusive `else` branch.
- Reading `x` after an `std.if` join where either live branch moved `x` is rejected.
- Moving an outer binding inside a loop body is rejected on the loop back-edge, whereas moving a binding declared *inside* the loop body is allowed because each iteration binds it afresh.

### Runtime and comptime aggregate value projection

Struct types act as constructors (`point(a, b)`).
You can read or functionally update struct fields and fixed-array elements **by value** at both comptime and runtime without manually spilling to a stack pointer:

```doir
f_x : std.meta.entity = std.meta.entity_of(point.x)
f_y : std.meta.entity = std.meta.entity_of(point.y)

swap_point : (p: point) -> point = {
	px : std.i64 = std.extract_field(p, f_x)
	py : std.i64 = std.extract_field(p, f_y)
	p1 : point = std.insert_field(p, f_x, py)
	p2 : point = std.insert_field(p1, f_y, px)
	_ : _ = std.return(p2)
}
```

Arrays have matching `std.extract_element(arr, index)` and `std.insert_element(arr, index, value)` primitives.
Lowering folds constant/literal projections in SSA and loads directly from frame-backed aggregate slots with zero redundant copies.

---

## 5. Control Flow, Loops, `std.defer`, and Strict `tail` Calls

All control flow in DOIR is expressed through functions taking `block` arguments:

### Selection (`std.if`)

Both branch blocks terminate with `std.block_result(value)` matching the destination binding's type (`D-Return`):

```doir
choose : (cond: std.u1, a: std.u64, b: std.u64) -> std.u64 = {
	t_blk : block = { _ : _ = std.block_result(a) }
	f_blk : block = { _ : _ = std.block_result(b) }
	out : std.u64 = std.if(cond, t_blk, f_blk)
	_ : _ = std.return(out)
}
```

### Pure loops (`std.while`, `std.for`) vs. explicit heap collection (`std.collect_while`, `std.collect_for`)

`std.while` and `std.for` **never allocate on the heap**:
- When their body yields `std.nothing`, they return `void`.
- When their destination is a fixed `std.types.array(T, n)` and the trip count is comptime-known and equal to `n`, they collect values purely on the stack/SSA.
- Because bindings are `SSA`, loop counters live in a stack cell allocated before the loop (`std.stack.allocate`).

When you explicitly want a runtime-sized heap collection, call `std.collect_while` or `std.collect_for` into a `pointer(T)` destination:
- They return a standard `std.fat_pointers` heap allocation (`std.fat_pointers.size(buf)` reads the element count, and `std.fat_pointers.free(buf)` releases it).
- A disarmable `std.defer` automatically frees the temporary buffer on early `std.jump_to`, `std.return`, or unwind so jumping out of a collecting loop never leaks memory.
- On allocation failure or overflow, collection fails fast, frees any partial buffer, and returns null.

### Labels as `break` and `continue`

Early loop exits use ordinary labels (`std.place_label` and `std.jump_to`, returning `void`).
Place a label after a loop for `break`, or at the end of a `std.for` body (before `step`) for `continue`.

### Lexical cleanup with `std.defer`

`std.defer(cleanup_block)` registers a `void`-yielding block that runs in reverse registration order (LIFO) before every terminator exiting its enclosing block (`std.block_result`, `std.jump_to` leaving the scope, `std.return`, `tail`, `std.halt`, `std.os.process.exit`, and foreign C++ exception unwinds on ELF64 Linux):

```doir
u8_ptr : type = std.types.pointer(std.u8)

with_buffer : (n: std.pointer_sized) -> std.u64 = {
	buf : u8_ptr = std.fat_pointers.allocate(n)
	cleanup : block = {
		_ : void = std.fat_pointers.free(buf)
		_ : _ = std.block_result(std.nothing)
	}
	_ : void = std.defer(cleanup)
	count : std.pointer_sized = std.fat_pointers.size(buf)
	out : std.u64 = std.numbers.widen(count)
	_ : _ = std.return(out)
}
```

### Strict O(1) `tail` calls

Prefixing a call with `tail` (`_ : _ = tail recurse(next, acc)`) guarantees an **O(1)-stack sibling jump** (`jmp` on x86-64, `jumpTo` on Mizu) after running active defers and tearing down the caller's frame.
Explicit `tail` is strict: if a sibling jump cannot be emitted (for example, outgoing stack arguments exceed incoming stack slots, caller and callee have mismatched ABIs or `sret`/variadic conventions, or the call crosses a `T-Bridge`), DOIR reports a compile-time `B-Tail` error instead of silently falling back to `call` + `ret`.

---

## 6. Memory, Fat Pointers, Primitives, and Opt-In `std/fp/` Libraries

### Stack allocation and alignment

- `p : ptr_t = std.stack.allocate(T)` (or `std.stack.allocate(T, align)` with comptime power-of-two `align`, defaulting to `0` for natural alignment) reserves a static frame slot.
- `raw : std.byte_pointer = std.stack.push(byte_count, align)` dynamically reserves ABI-aligned stack bytes while anchoring the frame pointer; reclaim it with `_ : void = std.stack.restore(raw)`.
- `std.pointers.{load, store, load_volatile, store_volatile}` accept a trailing optional comptime `alignment: std.pointer_sized = 0` parameter — pass `1` for explicitly unaligned accesses!

### Bulk memory, bit/wide-integer, float, and hint primitives

- `std.memory.{copy, move, set, compare}` — portable bulk memory operations (software-emulated and hardware-overridable).
- `std.integer.{leading_zeros, trailing_zeros, count_ones, byte_swap, rotate_left, rotate_right, multiply_high, add_with_carry, subtract_with_borrow}` — portable bit manipulation and double-width arithmetic.
- `std.float.{fused_multiply_add, abs, copysign, floor, ceil, trunc, round}` — IEEE 754 math and rounding.
- `std.unreachable()`, `std.assume(cond)`, `std.expect(value, expected)`, and `std.prefetch(ptr, write, locality)` — low-level optimizer hints (`std.unreachable` and false `std.assume` are compile errors if reached at comptime).

### Always-loaded fat pointers (`std.fat_pointers`)

`std.fat_pointers` is always available in `std` and follows `libfp`'s in-band layout:
- A plain `pointer(T)` pointing at element 0, preceded immediately in memory by `std.fat_pointers.header { kind, count }` and followed by a trailing NUL byte so `std.byte_pointer` fat pointers are directly usable as `std.null_terminated_string` C strings.
- Functions: `allocate(count)`, `allocate_with(count, alloc)`, `allocate_on_stack(count)`, `resize(ptr, new_count)`, `resize_with(ptr, new_count, alloc)`, `free(ptr)`, `free_with(ptr, alloc)`, `size(ptr)`, `kind(ptr)`, `valid(ptr)`, `set_count(ptr, n)`, and `set_kind(ptr, tag)`.
- Pluggable allocators share one `std.fat_pointers.allocator_fn` callback signature defaulting to `std.os.heap`, so containers work identically in freestanding and custom-arena environments.

### Opt-in `std/fp/` container & algorithm libraries

Higher-level `libfp`-style data structures live in opt-in modules under `std/fp/` (imported explicitly via `std.import`, never baked into always-loaded `standard.doir`):

| Layer | Module | Contents |
| --- | --- | --- |
| Layer 0 (freestanding, zero-allocator) | `std/fp/lifecycle.doir` | Reflection-driven `is_bit_moveable`, `equal`, `content_hash`, `copy_into`, `move_into`, `zero_bytes` |
| Layer 0 | `std/fp/algorithms/hash.doir` | 64-bit FNV-1a (`hash_short_bytes`, `combine`, `chain_start`) and MurmurHash3_x64_128 (`hash_bytes`) |
| Layer 0 | `std/fp/algorithms/random.doir` | Deterministic SplitMix64 + xoshiro256** (`create_random`, `next_random`, `random_below`, `shuffle`) |
| Layer 0 | `std/fp/algorithms/sort.doir` | Zero-allocation `insertion_sort`, `quick_sort`, `is_sorted`, `reverse` |
| Layer 0 | `std/fp/algorithms/search.doir` | `linear_find`, `binary_search`, `lower_bound`, `upper_bound` |
| Layer 0 | `std/fp/string.doir` | Freestanding ASCII/UTF-8 byte & number helpers plus fat-pointer string builders (no Unicode tables) |
| Layer 0 (separate) | `std/fp/unicode.doir` | Strictly separate opt-in Unicode scalar classification, case mapping, and display width |
| Layer 1 (allocator-parameterized) | `std/fp/dynarray.doir` | Growable contiguous `dynamic_array(T)` over `std.fat_pointers` |
| Layer 1 | `std/fp/pagedarray.doir` | `paged_array(T)` with stable element addresses across growth |
| Layer 1 | `std/fp/hashtable.doir` | Open-addressing `hash_table(K, V)` over `fp.algorithms.hash` + `fp.lifecycle` |
| Layer 1 | `std/fp/tree.doir` | Zero-allocation binary/general tree traversals and AVL balancing primitives |
| Layer 1 | `std/fp/rope.doir` | Persistent reference-counted balanced text rope (`create`, `share`, `edit`, `line_of`, `line_start`) |
| Layer 2 (OS wrapper) | `std/fp/os_io.doir` | Thin `read_file` (returning a fat `byte_pointer`), `write_file`, `append_file`, `exists`, `remove_file`, `print_line` over `std.os` |

---

## 7. Symbols, Custom Sections, Inline Assembly, and Low-Level Modes

### Linker and symbol modifiers (`std.symbols.*`)

Symbol metadata modifiers work uniformly on functions, static slots, and entire namespaces (inheriting down `Parent` chains via `AT-Inherit`):
- `std.symbols.set_symbol_name(decl, name)` — overrides the emitted linker symbol name.
- `std.symbols.set_weak(decl_or_ns)` — marks symbols `STB_WEAK`.
- `std.symbols.set_visibility(decl_or_ns, vis)` — sets `default`, `hidden`, or `protected` visibility.
- `std.symbols.set_section(decl_or_ns, section_handle)` — places symbols into a typed `compiler.section` handle created with `compiler.sections.make(name, flags, align)` (and optional `compiler.sections.set_address` for freestanding memory maps), keeping section flags and alignment explicit instead of guessing from raw strings.
- `std.symbols.set_section_group`, `set_symbol_version`, `set_initialization_priority`, `set_exception_personality`, and `mark_no_unwind`.

### 1-to-1 backend architecture files as inline assembly

DOIR has no separate inline-assembly string mini-language.
Instead, any function whose body calls `compiler.assembler.*` emitters is lowered inline directly into the caller's instruction stream with full register-allocator participation:
- `compiler.assembler.pin_register(param, phys_reg)` pins a parameter or result to a fixed hardware register.
- `compiler.assembler.clobber_registers(r0, r1, ...)` tells `assign_registers` to evict live values across fixed-clobber instructions (`idiv`, `cpuid`, `rdtsc`, `syscall`).
- `compiler.assembler.alias_registers(wide_reg, narrow_reg)` declares overlapping physical registers (`rax`/`eax`/`ax`/`al`, `xmm`/`ymm`/`zmm`).

On x86-64 targets, `architecture.x86.64.doir` exports ready-to-call SSA wrappers including `x64.cpuid`, `x64.rdtsc`, `x64.pause`, `x64.mfence`, and `x64.syscall`.

### Low-level function modes (`naked` and `no_red_zone`)

- `std.functions.mark_naked(fn_t)` suppresses ABI prologue and epilogue emission for interrupt handlers, trampolines, and context switches (the body must consist solely of inline machine emitters and terminators).
- `std.functions.mark_no_red_zone(fn_t)` forbids red-zone stack access below `rsp` for kernel and signal-safe code.

---

## 8. ECRS Attributes, Pure-DOIR Passes, and Debugging

### Typed ECRS attributes

Any struct type doubles as an ECRS attribute component (`AT-Type`, `AT-Set`):

```doir
hot_hint : type = { weight : std.u32 }

work : (x: std.u64) -> std.u64 = { _ : _ = std.return(x) }
w : std.u32 = 10
hint : hot_hint = hot_hint(w)
_ : hot_hint = std.attributes.set(work, hot_hint, hint)
```

Passes (`compiler.levels.bind_pass`), pure memoized queries (`compiler.levels.bind_query`), and calling-convention lowering passes (`compiler_impl.lower_abi`) inspect and transform the ECRS directly through `std.attributes` and `std.meta.builder`.

### Inspecting expansions and comptime errors

When debugging generic specializations, ABI lowering, or compile-time failures:
- Run `doir --emit-ir my_func program.doir` to print the exact lowered DOIR IR of `my_func` after comptime folding, specialization, and lowering.
- Run `doir --trace-comptime program.doir` to print the full compile-time call and specialization chain leading to any `DG-Assert`, `C-Interpret`, or `C-Specialize` error.
