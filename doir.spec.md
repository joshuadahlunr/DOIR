# The DOIR Language Specification

> **Guiding Principle:** DOIR is a tiny, data-oriented compiler core where targets, ABIs, object formats, debug info, runtimes, frontends, and even `-O2` are all just imported libraries.

## Philosophy

DOIR aims to stay **small, simple, and fast** across five core tenets:

1. **One ECRS store:** If something is stored — syntax, bindings, types, attributes, effects, diagnostics, or lowered IR — it lives in the shared `libECRS` database (`IR-Build`, `AT-Core`).
2. **Libraries over compiler forks:** Targets, ABIs, object formats, OS layers, manglers, frontends, and optimization pipelines are ordinary DOIR libraries composed through levels (`T-Value`, `L-Lower`).
3. **Minimal syntax:** The core language stays at eight declaration forms; control flow, modifiers, and attributes are ordinary function calls rather than special syntax (`B-Inline`, `M-Flag`).
4. **No hidden magic or hidden allocations:** Comptime-to-runtime boundaries (`C-ToRuntime`), memory effects, and heap allocations (`B-Loop`) are explicit.
5. **1-to-1 architecture emitters:** Backend architecture libraries map directly onto hardware instructions and serve as DOIR's inline assembly (`T-Sig`, `REG-Phys`).

An intermediate representation and meta-language where the module is a single Entity-Component-Relation database (`libECRS`), every declaration is constructed through one canonical **Builder Interface** (`compiler.builder`), every value declaration is a **binding** (known at compile time or not), and bindings that survive to runtime are assigned to virtual and physical registers.

---

# Part I: Language Notation

DOIR does not possess intrinsic runtime semantics; a **level** supplies them.
Both the DOIR text parser and programmatic frontends (`I-Language`, C embedders, and DOIR passes) construct the exact same entity graph through `compiler.builder` (`IR-Build`).
In DOIR source code, every declaration except an alias produces a **binding** in the entity store: a named value, which may be known at compile time (comptime) or only at runtime; an alias only adds another name for an existing binding.
Every source identifier (including numbered names like `%1`) names a binding.

```
┌─────────────────────────────────────────────────────────────────────────┐
│                    DOIR Value & Register Architecture                   │
│                                                                         │
│  [ Source Level ]                                                       │
│   Assignment Statement (x : T = expr)                                   │
│          │                                                              │
│          ▼ produces & names                                             │
│   Binding ◄─────────────────────── Source Alias (y : alias = x)         │
│          │                         (another name for the same binding)  │
│  ────────┼────────────────────────────────────────────────────────────  │
│  [ Internal Compiler Lowering ]                                         │
│          │                                                              │
│          ▼ assigned to (if runtime)                                     │
│   Virtual Register (Temporary) ◄── compiler.assembler.share_register  │
│          │                         (merges two bindings into one vreg)  │
│          ▼ allocated to                                                 │
│   Physical Register / Spill Slot                                        │
└─────────────────────────────────────────────────────────────────────────┘
```

## 1. Syntax & Declaration Forms

The grammar is `doir.peg`.
Every line in DOIR is a declaration in one of eight forms.
Seven produce a **binding**; the alias form (#4) only adds a name for an existing one:

```rust
%1 : std.pointer_sized = 5                      // #1: Constant binding (number, character, or string)
%2 : block = {                                  // #2: Block binding (quoted code)
    six : std.pointer_sized = 6
    _ : _ = std.block_result(six)               // #3: Call binding
}
%3 : alias = %1                                 // #4: Source alias (a second name for binding %1)
math : namespace = {                            // #5: Namespace
    vec2 : type = {                             // #6: Aggregate type
        x : std.pointer_sized                   // #7: Valueless binding
        y : std.pointer_sized
    }
    length : (v: vec2) -> std.pointer_sized = {   // #8: Function Definition
      // Something useful should happen here...
      _ : _ = std.return(result)
    }
}
```

A constant is an integer (decimal, `0x` hex, `0b` binary, or `0o` octal, optionally preceded by `-` and allowing `_` digit separators; C-style leading-`0` octal such as `010` is rejected), a float (decimal or `0x` hexadecimal, optionally preceded by `-` and allowing `_` digit separators), a character in single quotes, a string in double quotes, or a raw string in `"""` delimiters; how each is typed is `V-Literal`.

The underscore `_` means two different things depending on position:

1. In a **name position**: gives the declaration a fresh name that no identifier can spell, so nothing can refer to it.
2. In a **type position**: requests bidirectional type deduction (`D-Deduce`).
   In the return position of a function type, `(...) -> _` is shorthand for a leading `deduced type` parameter returned by the function (`D-Return`).
   A parameter's type is never `_`; a deduced parameter is written `T: deduced type`.

Names like `%1` are ordinary single-segment identifiers (`Identifier`); qualified references join identifiers with `.` (`Path <- Identifier ('.' Identifier)*`), so a declaration or parameter name cannot contain an unquoted `.`.
`%"any text"` names a single identifier segment spelled by an arbitrary string.

A parameter name written in a type position names the type bound to that parameter, which is how a function type can say its return is the type of an argument: `min_value_t : type = (T: type) -> T`.

A type position is only ever a name or a function type (`TF-Name`).
A constructed type is never written inline: a type former is an ordinary comptime call, so its result is bound to a binding first, and that name is then used wherever the type is needed.

```rust
u8_pointer : type = std.types.pointer(std.u8)   // the call is a value; the name is the type
p : u8_pointer = std.stack.allocate(std.u8)
```

The same holds in a parameter line: `(p: u8_pointer)` is legal, `(p: std.types.pointer(std.u8))` is not.
What a parameter line cannot say — that an index is in range, that a pointer points to an aggregate — is stated with an assertion in the body (`DG-Assert`).
A parameter may carry a default constant (`(n: T = 0)`), used when a call omits it (`F-Default`).

All bindings are single static assignment (SSA); a binding is bound once and never mutated at runtime, so there is no `const` keyword for values.
Pointer types may be marked read-only (`std.types.read_only`), which raises a diagnostic if a value is stored through them.

A block may be the value of an assignment directly, without being named first (`assignment_value <- Block wsc`):

```rust
sum : std.pointer_sized = {
    a : std.pointer_sized = 5
    b : std.pointer_sized = 7
    total : std.pointer_sized = std.add(a, b)
    _ : _ = std.block_result(total)
}
```

The block's `std.block_result` value is the value of the assignment (`B-Result`), and the names declared inside it are local to it (`B-Scope`).
This is the idiomatic way to write a straight-line computation whose intermediate values would otherwise have to be hoisted to satisfy `WF-Arg`.
Here everything folds, so `sum` is another name for the comptime `total` (`C-Term`).

A declaration may carry no value at all:

```rust
malloc : (size: std.pointer_sized) -> std.byte_pointer   // #8 with a function type: a prototype
```

That spells a symbol DOIR does not define — one the comptime host supplies (`H-Hook`), one a lower level or a later file in the same level implements, or one the linker resolves (`I-Extern`).
Every function in `standard.doir` without a body is written this way.

A declaration ends at a newline, a `;`, a closing `}` (without consuming the `}`), or end of input.
A newline is `\n`, `\r\n` or a lone `\r`, as in C compilers such as GCC, so a file reads the same whichever convention wrote it: each is one line break, ending a line comment, a string literal and a line of a diagnostic's position alike.
Comments use `//` or `#` to end of line, or nesting `/* ... */` block comments.
Because `}` acts as a declaration terminator, an inline block does not need a trailing `;` before its closing brace:

```rust
guard : block = { _ : _ = std.return(std.false) }
skip  : block = { _ : _ = std.block_result(std.nothing) }
```

A declaration may end with a source annotation, `<file:line:column>` or `<"file":line-line:column-column>`, which sets its source location (`AT-Source`).

Besides declarations, a block may contain `language "name" { ... }` or `language "name" """ ... """` (using the same quote-run delimiter rule as `RawString`, for guest code containing unbalanced braces), which hands the enclosed text to another frontend (`I-Language`).

A bare call is never a statement: every line declares a binding, so an effect-only call uses the underscore name.

```rust
path : std.null_terminated_string = "./pointer.doir"
_ : _ = std.import(path)
```

`deduced`, `export`, `flatten`, `inline`, `internal`, `language`, and `tail` are reserved words and cannot stand alone as an identifier; a name that merely starts with one (`tail_count`) is fine.

## 2. Calls Take Binding Names

Every argument of every call is the name of a binding (`WF-Arg`).
There are no exceptions: not a literal, not a block, not a nested call.
Whatever a call needs is bound to a name on its own line first.

```rust
// INVALID
%5 : std.pointer_sized = std.add(%0, 6)
%5 : std.pointer_sized = std.add(%0, std.multiply(%1, %2))
%5 : std.pointer_sized = std.if(%cond, { _ : _ = std.block_result(%0) ; })

// VALID (%0, %1, %2 and %cond are runtime values)
six  : std.pointer_sized = 6
prod : std.pointer_sized = std.multiply(%1, %2)
%5   : std.pointer_sized = std.add(%0, prod)
then : block = { six_runtime : std.pointer_sized = std.comptime_to_runtime(six) ; _ : _ = std.block_result(six_runtime) ; }
else : block = { _ : _ = std.block_result(%0) ; }
%6   : std.pointer_sized = std.if(%cond, then, else)
```

`then` converts `six` to runtime because the branch is chosen at runtime, so the value it yields must exist at runtime (`C-Term`, `WF-ToRuntime`).

This is not a restriction invented for the spec; it is the shape the store already has.
A call entity carries its arguments as names (`LookupFunctionInputs`, [`core/source/doir/core/components/ast.d`](core/source/doir/core/components/ast.d)) that resolution turns into the binding entities of `FunctionInputs`.
A literal becomes a `ConstantValue` entity made by `create_integer_constant` / `create_float_constant` / `create_byte_constant`, and a block becomes a block entity made by `create_block`, before either is named in a call.
Naming the argument first is what the builder does anyway — the grammar says the same thing.

A call may be prefixed with `inline`, `flatten`, or `tail`, which applies to that call only (`C-Inline`, `B-Tail`).

## 3. Source Aliases vs. Virtual Register Aliasing

DOIR distinguishes between aliasing a binding in source code and aliasing internal virtual registers:

1. **Source Alias (`: alias =`):** Adds a second name for an existing binding (`A-Res`), and nothing more.
   The alias and its referent are the same object, so they share one type, one value, one virtual register and one physical register (`A-Transparent`).
   A call that hands back an existing type, function or binding also binds its destination as an alias (`A-Bind`).
2. **Virtual Register Alias (`compiler.assembler.share_register`):** Takes two distinct runtime bindings of one type and forces the compiler to assign them to the **same internal virtual register**, which subsequently maps to the **same physical register**.

```rust
// std.pointers.store returns its value argument, so %4 binds as a source alias of %3
// by A-Bind and automatically shares its virtual and physical register by A-Transparent:
%3 : std.pointer_sized = std.subtract(%2, %1)
%4 : std.pointer_sized = std.pointers.store(x, %3)

// Distinct runtime values whose live ranges do not overlap can share a register explicitly:
a : std.pointer_sized = std.add(%1, %2)
// ... a is consumed ...
b : std.pointer_sized = std.multiply(%2, %3)
_ : std.pointer_sized = compiler.assembler.share_register(a, b)
// bindings a and b are forced to share one virtual register and one physical register (REG-Share).
```

## 4. Functions & Calling Conventions

Functions are bindings whose type is `(args...) -> return`.
Omitting the return type means the return type is `void`; such a function returns `std.nothing`, the one value of type `void` (`WF-Void`).
Every function body must end with a terminator call such as `std.return`, `std.halt` or a `tail` call (`WF-Term`, `B-Tail`).
A function's parameters are in scope in its body (`R-Param`).

A function whose type carries neither `std.types.always_comptime` nor `std.types.never_comptime` runs in both stages, decided per call.
A call whose arguments are all comptime is folded (`C-Call`).
A call with any runtime argument is emitted against a specialization keyed on its comptime parameters (`C-Specialize`).
A parameter is comptime when its type is: an always-comptime type (`type`, `block`, `deduced type`, `pack`, or any type marked `std.types.always_comptime`, `C-Type`) or a function type (`C-FnType`).
Every other parameter is a runtime value in an emitted body, whatever its argument was, so it is never part of the key, and a comptime argument to it must be converted to runtime by the caller (`C-RuntimeParam`, `WF-ToRuntime`).
`std.types.always_comptime` on a function type makes every call fold; `std.types.never_comptime` makes every call emit, still specialized on its comptime parameters.

```rust
log_t : type = (level: std.u8, text: std.null_terminated_string) -> void
log : log_t = { ... }

msg   : std.null_terminated_string = "connecting"
msg_s : std.null_terminated_string = std.static.allocate_read_only(msg)
msg_r : std.null_terminated_string = std.comptime_to_runtime(msg_s)
_ : void = log(%level, msg_r)   // one body of log for every message
```

A function that needs a value at compile time asks for it in its parameter's type:

```rust
lane_count : type = std.types.distinct_copy(std.u8)
_ : type = std.types.always_comptime(lane_count)
splat_t : type = (T: type, lanes: lane_count, v: T) -> T
splat : splat_t = { ... }

four : lane_count = 4
_ : std.u32 = splat(std.u32, four, %v)   // a body of splat per (T, lanes)
```

Functions that are not inlined or evaluated away at comptime are emitted through the `compiler_impl` hooks every backend provides (`T-Sig`).

## 5. Deduction & Structural Types

Function parameters marked `deduced type` are solved bidirectionally (`D-Deduce`)—forward from argument binding types and backward from the declared type of the destination binding.
Deduced parameters are never written at the call site; the arguments bind, in order, to the remaining parameters.
A plain `type` parameter (as in `std.copy(v)`) is passed explicitly.
A deduced type that neither direction solves is an error, so the destination of a call returning `_` names its type: `_ : void = std.if(c, a, b)`.
A deduced type that only a constructed parameter type mentions, such as `T` in a pointer to `T`, is solved from the assertions that open the body (`D-Assert`).

```rust
my_promote : (Tret : deduced type, T : deduced type, value : T) -> Tret = { ... }
%12 : std.byte = my_promote(%4) // Tret = std.byte, T = typeof(%4)
```

DOIR types are structural (`S-Struct`): two types convert implicitly exactly when they have the same layout and the same shape, all the way down — the same pointee for pointers, the same field types for aggregates, the same signature for function types.
So `pointer(header)` and `std.byte_pointer` need an explicit `std.reinterpret_bits`.
Calling `std.types.distinct_copy` constructs a new type with the same layout and a distinct discriminator, blocking implicit conversion while still permitting explicit `std.reinterpret_bits`, which relabels a value's bits as another type of the same size without copying.

## 6. Programs, Files, and Targets

A program is a set of files, arranged into a tower of levels that the compiler reads from the files themselves before it evaluates anything (`L-Tower`, `L-Scan`).
The levels of the tower are each file's root, the builtin block, and each namespace that `compiler.levels.make` makes into a `compiler.level`.
`compiler.levels.lower_to(from, to, passes)` says that one level is lowered onto another by `passes` (`L-Lower`), and may be written in any file, so `std` never has to name the backends it runs on.
`compiler.levels.check(t, name)` adds a check to the semantic analysis a level runs over its own entities (`L-Sema`): a level defines its analysis with `check` and its lowering with `lower_to`, and neither needs a change to the compiler.
A level that writes no edge lowers onto the levels it names, so a program over `std` writes none.
A backend lowers onto `compiler.levels.builtin`, the builtin block, and the levels that do are the build's targets: the levels above them are evaluated and lowered once for each.
With more than one, `compiler.levels.set_host` marks the one that runs the program.
One file is the program: on the host its top-level declarations run top to bottom, starting from its first (`L-Entry`).
A build with no target gets one by default: the backend native to the machine the compiler runs on, or Mizu if that cannot be determined (`T-Value`).
There is no `main`.

A target need not be compiled from separate toolchains.
An implementation bakes in **Mizu** as its universal portable execution engine (plus `libffi` closures for native `address_of`) and executes DOIR-source native backends directly into memory via `format.jit.doir` (`H-Host`, `T-Intrinsic`).
An embedded JIT runs the core profile (`P-Core`): one target, zero incremental query engine overhead (`WaterfallDemand`), caller-supplied `.bin.doir` / VFS / disk prelude and backend (zero embedded `.doir` files), and on-demand per-function compilation (`L-Embed`).

A backend is composed of **four orthogonal layers**: an architecture (ISA encoding), an ABI (calling convention and register classes), an operating system (`std.os`), and an executable/object format.
Its namespace pastes an architecture file (`architectures/architecture.x86.doir`, `architecture.mizu.doir`, …), an ABI file (`abis/abi.x86_64.sysv.doir`, `abi.x86_64.preserve_xmm.doir`, `abi.mizu.doir`, …), an operating-system file (`os/os.linux.doir`, `os.freestanding.doir`, `os.comptime.doir`), and a format file (`formats/format.elf.doir`, `format.flat.doir`, `format.hex.doir`, `format.mizu.doir`, `format.jit.doir`), and their `std`, `machine`, and `compiler_impl` namespaces merge (`OS-Target`).
The architecture supplies `std`'s arithmetic, memory, and atomic primitives; the ABI supplies parameter/return marshaling, calls, and frames; the operating system supplies `std.os` (Part II §19); and the format supplies sections, debug/unwind writers, and artifact emission (Part II §20), so none of the four layers names another.
Several targets can also be bundled into one file whose slices are alternatives, as a macOS universal binary holds an x86_64 and an arm64 image (`O-Bundle`).

Build orchestration and optimization are ordinary DOIR libraries rather than CLI flag tables (`O-Build`, `OPT-Block`).
A top-level build script calls `compiler.build.{executable, native_library, object_file, module}` to produce one or more artifacts in a single build, and imports an optimization library (e.g. `optimize.pipelines.standard`, `optimize.pipelines.size`, or a domain-specific library pass) rather than passing an opaque `-O2` compiler flag; individual blocks can likewise attach optimization passes via `std.attributes` (`OPT-Block`).

```rust
x86_backend : namespace = { ... }      // machine, compiler_impl and the std bodies for x86
spirv_backend : namespace = { ... }
wasm_backend : namespace = { ... }
export targets : namespace = {
	export x86 : compiler.level = compiler.levels.make(x86_backend)
	export spirv : compiler.level = compiler.levels.make(spirv_backend)
	export wasm : compiler.level = compiler.levels.make(wasm_backend)
	_ : compiler.level = compiler.levels.lower_to(x86, compiler.levels.builtin, x86_passes)
	_ : compiler.level = compiler.levels.lower_to(spirv, compiler.levels.builtin, spirv_passes)
	_ : compiler.level = compiler.levels.lower_to(wasm, compiler.levels.builtin, wasm_passes)
	_ : compiler.level = compiler.levels.lower_to(std.level, x86, std_passes)   // std onto each backend
	_ : compiler.level = compiler.levels.lower_to(std.level, spirv, std_passes)
	_ : compiler.level = compiler.levels.lower_to(std.level, wasm, std_passes)
	_ : compiler.level = compiler.levels.set_host(x86)
}
```

Restricting a declaration to some of the build's targets is not syntax: it is a modifier call, `std.targets.compile_for`, which takes the declaration and a target and marks the declaration live on that target in place.
Repeated calls add targets:

```rust
dot : dot_t = { ... }            // lowered for every target in the build
kernel : dot_t = { ... }
_ : _ = std.targets.compile_for(kernel, targets.spirv)   // lowered only for the spirv target
scale : scale_t = { ... }
_ : _ = std.targets.compile_for(scale, targets.x86)
_ : _ = std.targets.compile_for(scale, targets.wasm)     // lowered for those two targets
```

A declaration never passed to `std.targets.compile_for` is live for every target its enclosing declaration is live for (`T-Live`).

## 7. The Builtin Block (Level 0)

Level 0 is the `compiler` level: the builtin block, the root of the last scope every lookup reaches (`R-Unqual`), stated as declarations in [`reference/compiler.doir`](reference/compiler.doir).
Under `H-Boot`, Level 0 holds only the **bootstrap** and the **floor** required by code that sits below `std` (Level-1 architectures, ABIs, OSes, formats, and builds that do not import `std` at all): primitive type formers, direct ECRS access (`compiler.attributes`), the canonical IR builder (`compiler.builder`), level/pass/query/frontend binding (`compiler.levels`), output sections/builds (`compiler.sections`, `compiler.build`), and register/assembler floor hooks.

**Builtin names reached unqualified.**
`type` and `block` carry `AlwaysComptime`.
`deduced type` (the entity `deduced_type`, since a declaration cannot spell two words) is a distinct always-comptime type whose parameters are solved by the call site (`D-Deduce`).
`void` is the empty type and `std.nothing` its only value (`WF-Void`).
`pack` is the always-comptime type of a variadic parameter (`F-Pack`).
`alias` and `namespace` are markers valid only as the declared type of an alias (`A-Res`) or a namespace (`R-Merge`), and `namespace` also as a parameter type of a level-0 builtin, which receives the namespace itself (`C-Valid`).
`_` in type position is a single placeholder that each use site replaces with its own type variable.
`compiler.paste_file` pastes a file in place, for levels below `std` (`I-Paste`).

**Comptime builtins** (their function types carry `AlwaysComptime`):

| Builtin                                                                                       | Signature                                                       | Purpose                                                                                                    |
| --------------------------------------------------------------------------------------------- | --------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------- |
| `compiler.paste_file`                                                                      | `(path: compiler.byte_pointer) -> compiler.pointer_sized`       | Pastes a file's declarations in place, as if written there; not an import (`I-Paste`).                 |
| `compiler.base_type`                                                                          | `(size_bits: pointer_sized, align_bits: pointer_sized) -> type` | Creates an unsigned integer base type carrying `Integer`; defines `compiler.bit`, `byte`, `u16`, `u32`, `u64`, `pointer_sized`. |
| `compiler.comptime_base_type`                                                                 | as `base_type`                                                  | As `base_type`, without `Integer`, carrying `AlwaysComptime` and a fresh discriminator; defines `compiler.entity`, `label`, `atomic_ordering`, `level`, `section`, `library`, and `assembler.register`. |
| `compiler.signed_base_type`                                                                   | as `base_type`                                                  | As `base_type`, carrying `Integer | Signed` and the reserved signed discriminator (`S-Numeric`); defines `compiler.i32`, `i64`, `machine.pointer_difference` and optional `machine.i*`. |
| `compiler.float_base_type`                                                                    | as `base_type`                                                  | As `base_type`, carrying `Float` and the reserved IEEE float discriminator (`S-Numeric`); defines optional `machine.f16`, `f32`, and `f64` (`T-Optional`). |
| `compiler.bfloat_base_type`                                                                   | as `base_type`                                                  | As `base_type`, carrying `Float | BFloat` and a reserved discriminator distinct from IEEE floats (`S-Numeric`, `N-Float`); defines optional `machine.bf16` (`T-Optional`). |
| `compiler.extended_float_base_type`                                                           | as `base_type`                                                  | As `base_type`, carrying `Float | ExtendedFloat` and a reserved discriminator distinct from IEEE binary floats (`S-Numeric`, `N-Float`); defines optional `machine.f80` (`T-Optional`). |
| `compiler.sections.make`                                                                      | `(name: byte_pointer, flags: pointer_sized, alignment: pointer_sized) -> section` | Makes an output section; the flags are `sections.executable`, `writable` and `zero_filled` (`O-Section`). |
| `compiler.sections.set_address`                                                               | `(s: section, address: pointer_sized) -> section`               | Fixes the address a section is placed at (`O-Format`).                                                     |
| `compiler.emit`                                                                               | `(s: section, b: byte) -> byte`                                 | Appends one byte to a section (`O-Section`).                                                               |
| `compiler.emit_bytes`                                                                         | `(s: section, bytes: byte_pointer) -> byte`                     | Appends a string of bytes to a section.                                                                    |
| `compiler.emit_bits`                                                                          | `(T: deduced type, s: section, value: T, count: pointer_sized) -> pointer_sized` | Appends the low `count` bits of `value`, an integer of at most 64 bits such as a register, in the target's bit order (`O-Bits`). |
| `compiler.emit_artifact`                                                                      | `(s: section, path: byte_pointer) -> section`                   | Writes section `s` to the file `path` under the build's output directory, once the build succeeds (`O-Artifact`). |
| `compiler.reserve`                                                                            | `(s: section, size: pointer_sized) -> pointer_sized`            | Appends `size` zero bytes; the only write a zero-filled section accepts (`O-Section`).                     |
| `compiler.position`                                                                           | `(s: section) -> pointer_sized`                                 | Offset of the cursor in the current contribution to `s` (`O-Fixup`).                                       |
| `compiler.patch`                                                                              | `(s: section, offset: pointer_sized, b: byte) -> byte`          | Overwrites a byte already in the current contribution to `s` (`O-Fixup`).                                  |
| `compiler.relocate`                                                                           | `(s: section, offset: pointer_sized, target: entity, kind: pointer_sized, addend: pointer_sized) -> pointer_sized` | Records that the bytes at `offset` hold `target`'s address (`O-Fixup`). |
| `compiler.assembler.bit_order`                                                                | `(order: pointer_sized) -> pointer_sized`                       | Declares the order `emit_bits` fills a byte in: `most_significant_first` or `least_significant_first` (`O-Bits`). |
| `compiler.levels.bundle`                                                                      | `(from: level, targets: pack) -> level`                         | Makes `targets` the alternative slices of one file that `from` writes, and returns `from` (`O-Bundle`).    |
| `compiler.sections.*`, `compiler.symbols.*`, `compiler.relocations.*`, `compiler.artifacts.*` | see [`reference/compiler.doir`](reference/compiler.doir)        | What a format's writer reads of the placed object, and a bundle's of its slices (`O-Format`, `O-Bundle`).  |
| `compiler.levels.make`                                                                        | `(implementation: namespace) -> level`                          | Makes a namespace a level of the tower (`T-Value`, `L-Scan`).                                              |
| `compiler.levels.this_file`                                                                   | `() -> level`                                                   | The root of the file it is written in, as a level (`T-Value`).                                             |
| `compiler.levels.lower_to`                                                                    | `(from: level, to: level, passes: byte_pointer) -> level`       | Lowers `from` onto `to` by `passes`, and returns `from` (`L-Lower`).                                       |
| `compiler.levels.check`                                                                       | `(t: level, name: byte_pointer) -> level`                       | Adds the check `name` to `t`'s semantic analysis, and returns `t` (`L-Sema`).                              |
| `compiler.attributes.*`, `compiler.attributes.core.*`                                         | `{id_of_type, id_of_name, set_attribute_id, set_inheritable, has, has_effective, mark, set, get, get_effective, query_count, query_at, active_target}` + pinned schemas `1..37` | Direct, zero-allocation ECRS attribute reads/writes, lexical `Parent`-chain inheritance (`AT-Inherit`), pinned core schemas/flag bits (`1..21` core IR/debug, `22..23` regalloc/frames, `24..28` `libparse` CST/diagnostics, `29..35` aliasing/TBAA/provenance/GC/unwind, `36..37` ABI & mangler overrides; `38..63` reserved), and flat-slice store queries at every level, including Level-1 formats and `std`-free builds (`AT-Query`, `AT-Core`, `ABI-Override`, `SYM-Mangle`). |
| `compiler.entity_of`, `from_entity`, `field_of`, `retype_string`, `handle_equal`              | see [`reference/compiler.doir`](reference/compiler.doir)        | Entity handle conversions (`RF-Entity`), zero-memory comptime aggregate field projection (`AT-Core`, `MEM-Escape`), host/target comptime string retyping (`H-Target`), and handle identity equality (`N-Kind`, `L-Mono`). |
| `compiler.builder.*`                                                                          | `{create_block, create_namespace, create_type, create_function_type, create_parameter, create_function, create_valueless, create_alias, create_integer_constant, create_float_constant, create_byte_constant, create_call, append_argument, clone_block, use_count, use_at, replace_*, move_statement, remove_statement, apply_flag, set_source_location, report_diagnostic, verify, add_extra_successor, extra_successor_at}` | Canonical programmatic IR builder with incremental O(1) def-use queries, Level-0 diagnostics, and structural verification, used by the DOIR parser, `I-Language` frontends, C embedders, and DOIR passes (`IR-Build`, `IR-Invariants`, `IR-Clone`, `CFG-Edge`, `S-Error`). |
| `compiler.levels.bind_pass`, `bind_query`, `bind_frontend`, `bind_peg_frontend`, `bind_frontend_extension` | see [`reference/compiler.doir`](reference/compiler.doir)        | Binds a DOIR function as a check/lowering pass (`L-Bind`), pure memoized analysis query (`Q-Library`), raw-byte or `libparse` PEG/Pratt CST frontend, or whole-file extension dispatch (`I-Language`). |
| `compiler.levels.set_host`                                                                    | `(t: level) -> level`                                           | Marks the target that runs the program's root as a script (`L-Entry`, `T-Value`).                          |
| `compiler.jit_backend`                                                                        | `(t: level) -> level`                                           | Selects the level whose DOIR-source backend compiles comptime and JIT code (`H-Host`, `T-Value`).         |
| `compiler.build.*`                                                                            | `{executable, native_library, object_file, module}`             | Declares build outputs from a top-level DOIR build script (`O-Build`).                                    |
| `compiler.shift_right`                                                                        | `(value: pointer_sized, arg: pointer_sized) -> pointer_sized`   | Comptime shift used by instruction encoders.                                                               |
| `compiler.truncate_to_byte`                                                                   | `(value: pointer_sized) -> byte`                                | The one narrowing conversion, used by instruction encoders.                                                |
| `compiler.pointer`                                                                            | `(T: type) -> type`                                             | Pointer constructor (`M-Ctor`); `std.types.pointer` above level 0.                                         |
| `compiler.always_comptime`, `always_inline`, `never_comptime`, `mark_terminator`, `runtime_variadic` | `(T: type) -> type`                                      | Flag modifiers (`AlwaysComptime`, `Inline`, `NeverComptime`, `Terminator`, `RuntimeVariadic`); mirrored in `std.functions` / `std.types` (`WF-Term`, `F-Pack`). |
| `compiler.assembler.register_for`                                                             | `(T: type, value: T) -> register`                               | The physical register holding a runtime value; receives the binding, not its value (`C-Valid`).            |
| `compiler.assembler.return_register`                                                          | `(_: type) -> register`                                         | The register a function returns through.                                                                   |
| `compiler.assembler.placed_label`, `label_number`                                             | `() -> pointer_sized`, `(target_label: label) -> pointer_sized` | The number of the label the line being lowered places, and of a named label, each placement its own, for a machine that marks labels in its code (`B-Label`). |
| `compiler.assembler.caller_saved_registers`, `callee_saved_registers`, `argument_registers`, `scratch_registers` | `(first: register, last: register) -> register` | Declares the machine's register classes and reserved scratch registers (plus optional `float_*_registers` and `vector_*_registers` for separate floating-point and SIMD vector banks); repeated calls add ranges in order rather than replacing them. |
| `compiler.assembler.frame_size`, `frame_alignment`, `callee_saved_count`, `callee_saved_at`, `stack_offset` | see [`reference/compiler.doir`](reference/compiler.doir) | Frame size, alignment, used callee-saved registers, and `std.stack.allocate` offsets read from Level-0 ECRS `FrameLayout` (22) and `StackOffset` (23) for `compiler_impl.prologue` and `epilogue` (`REG-Phys`). |
| `compiler.argument_count`                                                                     | `(call: entity) -> pointer_sized`                               | Number of arguments passed to `call`; allows `compiler_impl` hooks to marshal arguments without violating `L-Mono`. |
| `compiler.argument`                                                                           | `(call: entity, i: pointer_sized) -> entity`                    | Returns the binding entity handle of argument `i` of `call` (`L-Mono`, `T-Bridge`).                        |

**Other builtins** (runtime or marker functions): `compiler.indicate_return` marks what a body hands back; `compiler.return` and `compiler.block_result` (`(T: deduced type, value: T) -> T`, marked `Terminator`) say which register it is handed back in; `compiler.assembler.pin_register(T: type, value: T, register)`; `compiler.assembler.share_register(T: deduced type, a: T, b: T) -> T`; `compiler.assembler.begin_register_allocation`.
Constants and types: `compiler.bit`, `compiler.byte`, `compiler.u32`, `compiler.i32`, `compiler.u64`, `compiler.i64`, `compiler.pointer_sized` (host word), `compiler.byte_pointer`, `compiler.error_type` (poison error sentinel, `S-Error`), `compiler.entity` and `compiler.invalid_entity` (`E-Remap`), `compiler.label` (`B-Label`), `compiler.atomic_ordering` (`MEM-Atomic`), `compiler.level` (a level of the tower, always-comptime, `T-Value`), `compiler.levels.builtin` (the builtin block as a level, `L-Lower`), `compiler.section` (an output section, always-comptime, `O-Section`), and the portable relocation kinds `compiler.relocations.absolute_64` (0), `absolute_32` (1), `pc_relative_32` (2), `thread_local_offset_32` (3), `thread_local_indirect_offset_32` (4), `got_pc_relative_32` (5), with kinds `>= 64` reserved for target-defined relocations (`MEM-TLS`, `O-Fixup`).

---

# Part II: Formal Semantics

Part II separates cleanly into two contracts sharing one specification:

- **Core Compiler & ECRS Engine Contract (§§1–12, §§16–18, §20):** What the tiny host compiler core implements — ECRS store and target keying, the canonical Builder Interface (`IR-*`), name/alias resolution, structural typing and modifiers, demand-driven comptime evaluation, library-defined queries (`Q-Library`), flat CFG (`Flags.Terminator`, `tail`, `label`, `jump`, `ExtraSuccessor`, `EffectEdge`), direct/indirect calls, stratified levels and passes (`L-*`, `OPT-Block`), register allocation, and sections/build scripts (`O-*`).
- **Standard Library (`std`) Contract (§7 `B-If`/`B-Loop`/`B-Defer`, §§13–15, §19):** Portable higher-level semantics supplied by `std` libraries, `std` passes, and 4-layer target files *above* the tiny core — `std`'s infinite-register Mizu abstract machine (`STD-Machine`), structured control flow, arithmetic, SIMD vectors (`SIMD-Vector`, `SIMD-Legalize`), software emulation, memory/volatile/atomics/TLS, diagnostics, `std.os`, and importable optimization libraries (`std/optimize.doir`).

Every rule in this part carries a tag, and the tags are the keys of the conformance corpus: each rule has at least one test that it alone decides, and changing a rule means changing the corpus entry named by its tag.
An implementation conforms when it accepts and rejects exactly the files the corpus says and reports the diagnostic the rule names.
A rule with no corpus entry is not yet a rule the implementation is obliged to honour.

An implementation conforms to one of two profiles sharing the **same unified semantic engine** (parameterized by demand: `WaterfallDemand` vs `QueryDemand`), and the corpus says which profile each case is for.
The rules state what a program means, not how an implementation finds it out: `QueryDemand` memoizes each answer and re-runs it incrementally after an edit, and `WaterfallDemand` computes each answer once in lexical order, and both must give identical answers.

- **[P-Full] The Full Profile:**  
  $$
  \text{every rule of Part II holds}
  $$
  > **In Plain English:** The full profile is the whole language: incremental `QueryDemand` memoization, custom towers (`L-Tower`), library-defined queries (`Q-Library`) and frontends (`I-Language`, backed by `libparse` for declarative PEG/Pratt CSTs), multiple targets per build (`T-Value`, `T-Bridge`), bundles (`O-Bundle`), top-level build scripts (`O-Build`), output to files (`O-Artifact`), and LSP support.
  > `bin/doir` and `libdoir` are full-profile implementations.
- **[P-Core] The Core Profile:**  
  $$
  \text{single target } D \text{ (baked-in Mizu or caller-supplied DOIR-source JIT target)} \quad \land \quad \text{one-shot } \mathrm{WaterfallDemand} \text{ (no incremental query graph, no multi-target bridges/bundles, no file artifacts)}
  $$
  $$
  \text{ill-formed in standalone P-Core user scripts: } \mathrm{compiler.levels.bundle},\ \mathrm{compiler.levels.set\_host}\text{ with } >1 \text{ target, cross-target } \mathrm{T\text{-}Bridge}\text{, and } \mathrm{compiler.build.*}/\mathrm{emit\_artifact}
  $$
  > **In Plain English:** The core profile is the lean embedded JIT profile (`libdoir_core` — Mizu JIT and Core JIT): it shares the exact same semantic engine, ECRS store, and `compiler.builder` as the full profile, but runs in single-target `WaterfallDemand` mode with zero query-entity overhead, zero `libparse` dependency, and compiles directly into memory (`L-Embed`).
  > Standalone `libdoir_core` embeds **zero** `.doir` source files: the host supplies `std` (optional) and any native DOIR-source backend via disk paths, precompiled `.bin.doir` bytes, or a VFS callback (`H-Host`).
  > Every rule the core profile accepts means the exact same thing under the full profile.

## 1. The Store, Bindings, and Internal Registers

A module is a pair $M = \langle E, C \rangle$ where $E \subseteq_{\mathrm{fin}} \mathbb{N}$ is a finite set of entity ids (each representing a **binding**, a type, a namespace, or an alias) and $C$ is a family of partial component maps $C : E \rightharpoonup V_C$ (component values which are defined in the following table).

| Component        | Codomain                              | Layer            | Meaning                                                                            |
| ---------------- | ------------------------------------- | ---------------- | ---------------------------------------------------------------------------------- |
| `Name`           | `StringId`                            | Source binding   | Interned declaration name; absent for `_` declarations.                            |
| `SymbolName`     | `StringId`                            | Source binding   | ABI symbol of a function or static; the `R-Mangle` name unless set by `M-SymbolName`.  |
| `Parent`         | `EntityId`                            | Source binding   | Enclosing block entity; for a parameter, its function type (`R-Param`); for a function type written in place, the declaration it types.                                                            |
| `Block`          | `EntityId*`                           | Source binding   | Ordered child binding declarations.                                                |
| `TypeOf`         | `EntityId`                            | Source binding   | Type binding of this value; `type` for a type entity.                              |
| `TypeDefinition` | $\mathbb{N}^3$                        | Source binding       | $\langle \text{size}, \text{align}, \text{unique} \rangle$ in bits.                |
| `Alias`          | `EntityId`                            | Source binding   | Makes this entity another name for a binding.                                      |
| `PointerInformation` | $E \times \mathbb{N} \times \text{Kind}$ | Source binding | $\langle \text{kind}, \text{pointee}, \text{count} \rangle$ (`pointer`, `array`, `function_pointer`, or `vector`, `M-Ctor`, `SIMD-Vector`). |
| `FunctionInputs` | `EntityId*`                           | Source binding   | Parameter bindings of a function type, or argument bindings of a call (`WF-Par`).  |
| `FunctionReturn` | `EntityId`                            | Source binding   | Return type binding of a function type (`void` when omitted), copied onto functions declared with it. |
| `Call`           | `EntityId`                            | Source binding   | Callee binding.                                                                    |
| `ConstantValue`  | number or byte string                 | Source binding   | Literal payload (`V-Literal`).                                                     |
| $C_A$            | value of type $A$                     | Attribute        | One component per attribute type $A$ (`AT-Type`, `AT-Query`).                      |
| `LoweredFrom`    | `EntityId` $\times$ `RegionRole`      | Provenance       | Source entity and structured control-flow role that produced a lowered entity (`AT-Core`). |
| `EffectEdge`     | `EntityId` $\times$ `EffectKind`      | Internal IR      | State-token ordering edge threading side effects, `volatile`, atomics, and `T-Bridge` barriers (`T-Order`, `MEM-Volatile`). |
| `ExtraSuccessor` | `EntityId*`                           | Internal IR      | Out-of-band CFG successor label(s) honored by lowering, dead-code elimination, and register allocation (`CFG-Edge`). |
| `VirtualRegister_\tau`  | `VirtualRegisterId`            | Internal IR      | The binding's internal virtual register (temporary) for target $\tau$ (`REG-Virt`).    |
| `PhysicalRegister_\tau` | `PhysicalRegisterId` $\cup$ `SpillSlot` | Internal Backend | The binding's assigned hardware register or spill offset for target $\tau$ (`REG-Phys`, `AT-Core`). |
| `FrameLayout_\tau` | $\mathbb{N}^2 \times \mathcal{R}^*$ | Internal Backend | Per-function frame size, alignment, and used callee-saved registers for target $\tau$ (`REG-Phys`, `AT-Core`). |
| `StackOffset_\tau` | $\mathbb{Z}$ | Internal Backend | Per-allocation frame offset for `std.stack.allocate` under target $\tau$ (`REG-Phys`, `AT-Core`). |
| `CodeSpan_\tau`    | `SectionId` $\times \mathbb{N}^2$     | Emission         | Placed section and `[start_offset, end_offset)` byte range emitted for an entity under target $\tau$ (`AT-Core`). |
| `Rank`           | `u16`                                 | Tower            | Rank of the entity's level in the tower (`L-Tower`).                               |
| `Flags`          | $\mathcal{P}(F)$                      | Metadata         | Set of flags from the table below.                                                 |
| `On`             | $\mathcal{P}(\text{target})$          | Metadata         | Targets given by `std.targets.compile_for`; absent means live wherever the parent is (`T-Live`). |
| `Overloads`      | $\mathcal{P}(\text{EntityId})$        | Metadata         | Member functions of an overload set, added by `std.functions.add_overload` (`TF-Overload`). |
| `AbiOverride`    | `EntityId`                            | Metadata         | First-class calling-convention ABI namespace entity attached to a namespace, function, or function type (`ABI-Override`, `ABI-Ptr`, `AT-Core` ID 36). |
| `ManglerOverride`| `EntityId` $\times$ `ManglerMode`     | Metadata         | Pure-DOIR symbol mangler hook or unmangled reset attached to a namespace or declaration (`SYM-Mangle`, `AT-Core` ID 37). |
| `InheritableAttribute` | $\mathbf{1}$                    | Metadata         | Marks a user-defined attribute type as lexically inheritable along `Parent` chains (`AT-Inherit`). |
| `Lowered`        | $\mathcal{P}(\text{target})$          | Descent          | Targets whose lowering has retired the entity (`L-Erase`); absent means retired under none. |

> **In Plain English:** Think of the compiler as an in-memory relational database or Entity-Component System (ECS).
> Every variable, type, namespace, and literal is just an ID number (an entity id $e$).
> Instead of using heavy object trees or separate debug/stackmap/unwind side tables, each ID has "rows" of data attached to it — its name, parent block, type, flags, assigned physical register, emitted byte span, CFG edges, and any user-defined library attributes (`AT-Core`, `AT-Query`).
> In a multi-target build (`T-Value`, `T-Split`), every target-sensitive component (resolved target-dependent answers, `VirtualRegister`, `PhysicalRegister`, and `CodeSpan`) is indexed by target $\tau$ (with target 0 as the zero-overhead single-target fast path), and `Lowered` relates an entity to every target whose descent has retired it.
> Each target's slice is written only by target $\tau$'s evaluation and lowering, allowing independent targets to coexist in the store without clobbering each other.

The flag set $F$:

| Flag                | Set by                                                         | Meaning                                                                   |
| ------------------- | -------------------------------------------------------------- | ------------------------------------------------------------------------- |
| `Valueless`         | Parser (declaration without `=`)                               | Declared without a value (struct fields, bodiless functions).             |
| `Namespace`         | `: namespace`                                                  | The entity is a namespace.                                                |
| `Export`            | `export`                                                       | Visible to importing files (`I-Export`) and exported as a public global native symbol when declared at a build root (`O-Visibility`). |
| `Internal`          | `internal`                                                     | Opts a declaration or namespace subtree out of enclosing `export` namespace propagation (`I-ExportNS`) and prevents public symbol export (`O-Visibility`). |
| `Comptime`          | `C-Constant`, `C-Call`, `C-Type`, `C-FnType`; comptime results (`FP-Address`, `MEM-Static`) | Known during the current level's comptime.                                |
| `AlwaysComptime`    | `std.types.always_comptime`; builtins `type`, `block`, `deduced type`, `pack`, `compiler.entity`, `compiler.level` | On a type: every value of it is `Comptime` (`C-Type`). On a function type, additionally: every call through it folds (`C-Call`). |
| `NeverComptime`     | `std.types.never_comptime`                                     | Calls through this function type are never folded (`C-Call`); they are still specialized (`C-Specialize`). |
| `Union`             | `std.types.union`                                              | Fields overlap at offset 0 (`S-Field`).                                   |
| `Packed`            | `std.types.packed`                                             | Fields are packed to the bit, with no padding (`S-Field`).                |
| `Integer`           | `compiler.base_type`, `compiler.signed_base_type`              | The type is a machine integer (`S-Numeric`, `N-Limits`).                  |
| `Signed`            | `compiler.signed_base_type`                                    | Arithmetic, comparison and extension on the type are two's-complement signed (`S-Numeric`). |
| `Float`             | `compiler.float_base_type`, `compiler.bfloat_base_type`, `compiler.extended_float_base_type` | Arithmetic and comparison on the type are floating-point (`S-Numeric`, `N-Float`). |
| `BFloat`            | `compiler.bfloat_base_type`                                    | Brain floating-point format (`bf16`: 8 exponent bits, 7 fraction bits; `S-Numeric`, `N-Float`). |
| `ExtendedFloat`     | `compiler.extended_float_base_type`                            | 80-bit IEEE extended floating-point format (`f80`, x87 `long double`: 15 exponent bits, 64 significand bits; `S-Numeric`, `N-Float`, `T-Optional`). |
| `Complex`           | `std.types.complex`                                            | Two-field floating-point aggregate using the target ABI's complex calling convention (`S-Struct`, `T-Optional`). |
| `ThreadLocal`       | `std.static.thread_local`                                      | Marks a valueless external global data prototype as thread-local (`I-Extern`, `MEM-TLS`). |
| `RuntimeVariadic`   | `compiler.runtime_variadic`, `std.functions.runtime_variadic`  | Trailing-`pack` function type uses runtime C-ABI variadic argument passing rather than per-shape specialization (`F-Pack`, `T-Optional`). |
| `ReadOnly`         | `std.types.read_only`                                       | Storing through a pointer of this type is a diagnostic.                   |
| `Inline`            | `std.functions.always_inline` on a function type; `inline` keyword on a call | The body is spliced into the caller (`C-Inline`).                         |
| `NeverInline`       | `std.functions.never_inline`                                   | Calls through this function type are never inlined by the optimizer; a call that must be spliced (`B-Inline`) is ill-formed. |
| `Flatten`           | `std.functions.always_inline_recursively` on a function type; `flatten` keyword on a call | The body and everything it calls are inlined.                             |
| `Tail`              | `tail` keyword on a call                                       | The call is emitted as a tail call (`B-Tail`).                            |
| `Terminator`        | `compiler.mark_terminator`, `std.functions.mark_terminator` on a function type | A call through this function type terminates its enclosing block (`WF-Term`, `B-Defer`). |
| `Pure`              | Compiler only                                                  | An unused call may be removed; never set on modifiers (`M-Impure`).       |
| `Vector`            | `std.types.vector`                                             | The type is a fixed-width SIMD vector (`SIMD-Vector`, `S-Struct`).        |
| `CxxUserCtor`       | `std.abi.cxx.mark_user_ctor` (`std/abi.cxx.doir`)              | Record type has a user-defined C++ constructor (`T-Optional`). |
| `CxxNonTrivial`     | `std.abi.cxx.mark_non_trivial` (`std/abi.cxx.doir`)            | Record type has a non-trivial C++ copy/move constructor or destructor (passed/returned indirectly via hidden pointer/sret under the Itanium C++ ABI, `T-Optional`). |
| `NoUnwind`          | `compiler.mark_no_unwind`, `std.symbols.mark_no_unwind`      | Calls through this function type cannot unwind across the call boundary; `lower_defers` elides cleanup landing pads when every call in scope is non-unwinding (`B-Defer`). |
| `CxxMemberFunction` | `std.abi.cxx.mark_member` (`std/abi.cxx.doir`)                 | Marks a function type as a C++ non-static member function for target C++ ABI rules. |
| `Naked`             | `std.functions.mark_naked`                                     | Suppresses ABI prologue and epilogue emission; body must consist solely of inline machine emitters and terminators. |
| `NoRedZone`         | `std.functions.mark_no_red_zone`                               | Forbids ABI red-zone usage below the stack pointer for kernel, interrupt, and freestanding code. |
| `AbiLowered`        | `compiler.attributes.flag_bits.abi_lowered_flag`               | Marks a lowered root whose calling-convention pass (`compiler_impl.lower_abi`) has already run so re-invocation is idempotent. |

### **[SSA] Single Static Assignment of Bindings**

$$
\text{Each declaration is one binding, assigned }\textbf{exactly once}\text{, never reassigned.}
$$

> **In Plain English:** Every name is set in stone the moment it is declared.
> You cannot reassign a binding or point an existing identifier to something else later in the program.
> A declaration inside a loop body is bound once per iteration, since each iteration runs the body afresh (`B-Loop`).

### **[E-Remap] Entity Renumbering**

$$
\frac{\pi : E \to E' \text{ a bijective renumbering} \quad \text{no comptime evaluation is running}}{\forall C, e: \quad C'(\pi(e)) = \pi^{*}(C(e))}
$$

where $\pi^{*}$ applies $\pi$ to every entity id inside a component value (`Parent`, `Block`, `TypeOf`, `Alias`, `Pointer`, `FunctionInputs`, `FunctionReturn`, `Call`, `LoweredFrom`, `EffectEdge`, `ExtraSuccessor`, the targets in `On` and `Lowered`, every attribute component $C_A$ whose value holds a `compiler.entity` or a function, the comptime value of every binding of an always-comptime type — `compiler.entity`, `compiler.level`, `type`, `block`, `pack` — or of a function pointer type, the positioned effect logs behind `C-Order`, and the keys and values of query entities).

> **In Plain English:** Entity ids are plain natural numbers and may be renumbered (compaction, canonical ordering, matching a reparse to the previous parse).
> A renumbering is sound only if every holder of an entity id is rewritten in the same step: entity-valued components, attribute values, comptime values that are entities (a `meta.entity` binding's value is an id), and query memo tables.
> Renumbering happens only between levels (`L-Stage`) or between edits, when no interpreted frame and no comptime memory exist (`MEM-Comptime`), so no entity id can be hiding in untyped bytes.
> The one value that does reach memory is a function address (`FP-Address`), which may be stored in static storage at comptime (`MEM-Static`); in memory it is a relocation the store issues and rewrites, never a raw id (`H-ABI`).
> `compiler.entity` is always-comptime, so an entity id never reaches runtime or static storage (`MEM-Escape`), preventing stale-entity corruption across renumberings.

---

## 2. Well-Formedness Rules

- **[val] Value Components:**  
  $$
  \text{val}(e) = \{\, k \in \{\text{ConstantValue}, \text{Call}, \text{FunctionReturn}, \text{Block}\} \mid e : k \,\} \;\cup\; \{\, \text{Valueless} \mid \text{Valueless} \in \text{Flags}(e) \,\}
  $$
  > **In Plain English:** The set of value sources an entity has: which of the constant, call, return-type and block components it carries, plus `Valueless` if it is explicitly marked as having no value.
- **[WF-Val] Single Binding Definition:**  
  $$
  \frac{e : \text{TypeOf} \quad e \not: \text{TypeDefinition}}{|\text{val}(e)| = 1 \;\lor\; \text{val}(e) = \{\text{FunctionReturn}, \text{Block}\} \;\lor\; \text{val}(e) = \{\text{FunctionReturn}, \text{Valueless}\}}
  $$
  > **In Plain English:** Every typed variable has exactly one source of data: a literal, a call result, a code block, or explicitly nothing (`Valueless`, e.g. a struct field).
  > Functions are the only exception, in two shapes: a defined function carries its return type and its body; a declared-but-undefined function (a prototype) carries its return type and `Valueless`.
  > A type entity's value is its definition (`WF-Kind`).
- **[WF-Arg] Arguments Name Bindings:**  
  $$
  \frac{c : \text{Call} \quad a \in \text{FunctionInputs}(c) \quad a \text{ is a literal, a block, or a nested call}}{\text{ill-formed}}
  $$
  > **In Plain English:** You cannot nest anything inside a function call: no `add(1 + 2)`, no `store(p, 0)`, no inline block handed to `std.if`.
  > Every piece of data — a constant, a block, an intermediate — gets its own line and its own name, and only that name is passed.
- **[WF-Order] A Binding Is Read After It Is Bound:**  
  $$
  \frac{a \in \text{FunctionInputs}(c) \quad b = \alpha(a) \quad b \text{ is not a type, function, namespace, or label (B-Label)} \quad \text{bind}(b) > \text{pos}(c)}{\text{ill-formed}}
  $$
  > **In Plain English:** Name resolution is order-independent (`R-Order`), so a function or a type may be mentioned before the line that declares it, and so may a label, which a forward jump has to name (`B-Label`).
  > A *value* is not: under `SSA` it has one binding, and under `C-Order` store effects run in lexical position, so reading `x` on the line above the one that binds `x` reads a binding that has no value yet.
  > A block argument is checked at the call that splices it, not at the line that declares the block, which is why a branch may read a name bound after the branch is written but before the `std.if` that runs it.
  > Bridging a limit before the limit is computed is the commonest form of this error.
  > When jumps are involved, "before" means on every path that reaches the read (`B-Label`).
- **[WF-ToRuntime] Runtime Operands Are Named and Converted to Runtime:**  
  $$
  \frac{c : \text{Call} \quad c \text{ is emitted (neither folded nor inlined)} \quad a \in \text{FunctionInputs}(c) \quad a \text{ is not a specialization key of } c \text{ (C-Specialize)} \quad \text{Comptime} \in \text{Flags}(a) \quad \text{AlwaysComptime} \notin \text{Flags}(\text{TypeOf}(a)) \quad \alpha(\text{Call}(c)) \neq \mathrm{std.comptime\_to\_runtime}}{\text{ill-formed}}
  $$
  > **In Plain English:** A comptime binding exists only in the compiler.
  > An emitted call to a function with a body binds the arguments of its comptime parameters into a specialization (`C-Specialize`), so they never become operands.
  > The arguments left are those that are not keys: every argument of a prototype without a body (a machine primitive or a linked symbol) or of an indirect call (`FP-Call`), and every argument of a runtime parameter (`C-RuntimeParam`).
  > They are runtime operands, so a comptime binding of an ordinary value type cannot be passed as one without first being converted to runtime by `std.comptime_to_runtime` (`C-ToRuntime`).
  > Literals are the commonest case: a number, string or character is comptime by `C-Constant`, so every constant a primitive such as `std.add` needs has to be named and converted to runtime first.
  > Values of always-comptime types (types, blocks, packs, entities) are exempt: a primitive such as `std.copy(v)` consumes its type in the compiler when the instruction is selected, not as an operand.
  > A body cannot consume one without a copy of its own, so passing one through a function pointer is ill-formed (`FP-Call`).
  > A folded or inlined call is not emitted, so it is not subject to the rule; the transition primitive is exempt, since converting to runtime is exactly what it does.
  > An emitted terminator is a call like any other (`C-Term`).
- **[WF-Term] Explicit Flag-Driven Terminators:**  
  $$
  \mathrm{isTerm}(c) \iff c : \text{Call} \land \bigl(\text{Tail} \in \text{Flags}(c) \;\lor\; \text{Terminator} \in \text{Flags}(\alpha(\text{TypeOf}(\alpha(\text{Call}(c)))))\bigr)
  $$
  $$
  \mathrm{isLabel}(c) \iff c : \text{Call} \land \alpha(\text{TypeOf}(c)) = \mathtt{compiler.label}
  $$
  $$
  \text{Every executed block } B = \langle s_1, \dots, s_m \rangle \text{ satisfies } m \ge 1 \land \mathrm{isTerm}(s_m) \land \forall i < m.\ \bigl(\mathrm{isTerm}(s_i) \implies \mathrm{isLabel}(s_{i+1})\bigr)
  $$
  > **In Plain English:** Execution can never "fall off the edge" of a block, and no unreachable statement may follow a terminator inside the same block — the sole legal statement immediately following a terminator inside a flat block is a label placement (`std.place_label()`) opening a new reachable basic block (`B-Label`).
  > Instead of hardcoding a fixed list of names in the parser, termination is a first-class flag on function types (`Flags.Terminator`), set by `compiler.mark_terminator` (`H-Boot`) and `std.functions.mark_terminator` (`M-Flag`) — so `compiler.{return, block_result}`, `std.{return, block_result, halt, jump_to, jump_relative}`, `std.os.process.exit`, and any user- or library-defined noreturn function (such as `panic` or `abort`) are checked by one uniform semantic rule after resolution and type checking.
  > This applies to every executed block: function bodies, `block` bindings (including empty branches such as `skip : block = { _ : _ = std.block_result(std.nothing) }`, `WF-Void`), and an executable program's root on the host target (`L-Entry`).
  > Bodies that are never executed — a type definition, a namespace, an untaken `C-Splice` branch, a library/object/build-script root (`O-Build`), the root of a non-program file, or a compute target root (`L-Entry`) — are exempt.
- **[WF-Void] Returning and Yielding Nothing:**  
  $$
  \frac{f : (\dots) \to \mathtt{void} \;\lor\; \text{the value of block } B \text{ is unused}}{\mathrm{std.return}(\mathrm{std.nothing}) \text{ in } f \quad\text{and}\quad \mathrm{std.block\_result}(\mathrm{std.nothing}) \text{ in } B \text{ are the terminators that hand back no value}}
  $$
  > **In Plain English:** `std.nothing : void` is the single value of the empty type, made by `TF-Construct` with no fields.
  > A function with no return type ends `std.return(std.nothing)`, and a block run only for its effects ends `std.block_result(std.nothing)`.
  > Nothing is converted to runtime for it and it occupies no register: `void` has size 0, so `REG-Virt` never assigns it one.
- **[WF-Par] Bijective Parentage:**  
  $$
  e : \text{Parent} \land B = \text{Parent}(e) \implies e \in \text{Block}(B) \;\lor\; e \in \text{FunctionInputs}(B) \text{ with } B \text{ a function type} \;\lor\; e = \text{TypeOf}(B)
  $$
  > **In Plain English:** If declaration $e$ claims to live inside block $B$, then block $B$ must also list $e$ in its list of children.
  > The parent-child relationship must match on both sides.
  > Two entities have a parent that is not a block: a parameter, listed by its function type's `FunctionInputs` (`R-Param`), and a function type written in place (`x : (a: T) -> U = ...`), the type of the declaration that is its parent; their names resolve through that parent (`R-Unqual`).
- **[WF-Kind] Exclusive Entity Kinds:**  
  $$
  \text{Each entity } e \text{ is exactly one of: value } (e : \text{TypeOf},\ e \not: \text{TypeDefinition}),\ \text{type } (e : \text{TypeDefinition},\ \alpha(\text{TypeOf}(e)) = \mathtt{type}),\ \text{namespace } (\text{Namespace} \in \text{Flags}(e)),\ \text{alias } (e : \text{Alias}).
  $$
  > **In Plain English:** An entity has an unambiguous role, and each kind forbids the others' components.
  > A type is a value of type `type` that also carries its layout; its definition is its `Block` of fields (an aggregate), its `FunctionInputs` and `FunctionReturn` (a function type), its `Pointer` (a pointer or array), or nothing beyond its layout (a base type).
  > An alias is only a name: it carries `Name`, `Parent`, `Alias` and possibly the `Export` flag, nothing else; the type written on its declaration is checked against its referent and then dropped (`A-Bind`).
  > A namespace likewise carries no `TypeOf`: `namespace` is a marker, like `alias`.
  > A declaration that becomes an alias by `A-Bind` keeps its parsed components as inputs, but every read goes through $\alpha$ (`A-Transparent`), so they are never seen.
- **[WF-Unique] One Declaration per Name per Block:**  
  $$
  e_1 \ne e_2 \in \text{Block}(B) \quad \text{Name}(e_1) = \text{Name}(e_2) \implies \text{both are namespaces (R-Merge)}
  $$
  > **In Plain English:** A block may not declare the same name twice, whether by writing it twice or by importing it (`I-Import`).
  > Namespaces are the one thing that may be reopened, and `_` declarations have no name, so they never collide.

---

## 3. Name & Alias Resolution

- **[A-Res] Source Alias Resolution:**  
  $$
  \alpha(e) = \begin{cases} \alpha(\text{Alias}(e)) & \text{if } e : \text{Alias} \\ e & \text{otherwise} \end{cases}
  $$
  > **In Plain English:** When looking up what a source alias points to, the compiler follows the redirect chain all the way to the end until it finds the actual underlying entity ($\alpha$ means "resolve all aliases").
  > An alias is resolved where it is used, not where it is declared: an alias whose referent does not exist is well-formed until something uses it, and that use is the error (`T-Optional` depends on this).
  > An alias chain that returns to itself is a cycle (`Q-Cycle`).
- **[A-Transparent] Aliases Are Views:**  
  $$
  e : \text{Alias} \implies C(e) = C(\alpha(e)) \quad \text{for every component } C \notin \{\text{Name}, \text{Parent}, \text{Alias}\}, \text{ and } \text{Flags}(e) \setminus \{\text{Export}\} = \text{Flags}(\alpha(e)) \setminus \{\text{Export}\}
  $$
  > **In Plain English:** An alias is another name for the same object, not a new object.
  > Reading its type, value, flags, virtual register or physical register reads those of the aliased entity; in particular $\text{VirtualRegister}_\tau(e) = \text{VirtualRegister}_\tau(\alpha(e))$ and $\text{PhysicalRegister}_\tau(e) = \text{PhysicalRegister}_\tau(\alpha(e))$ for each target $\tau$.
  > The only flag an alias owns is its own `Export`.
- **[A-Bind] Results That Are Entities Bind as Aliases:**  
  $$
  \frac{\langle c : \tau = v \rangle \quad v \text{ hands back an existing entity } t \text{ (a type, a function, or a binding a splice hands back, C-Term)}}{\text{Alias}(c) := t \quad \text{and } \tau \text{ must be } \mathtt{type}, \mathtt{\_}, \text{ or } \sim \text{TypeOf}(t)}
  $$
  > **In Plain English:** A type former, a modifier, `set_symbol_name`, `from_entity`, `bind_arguments`, `packs.get`, and a block whose value is not emitted all hand back something that already exists.
  > The declaration receiving it becomes another name for it rather than a copy, so `a : type = list(std.u8)` and `b : type = list(std.u8)` name one type (`TF-Memo`), and `out : type = meta.from_entity(e)` names the type `e` stands for.
  > This is the only way a declaration with a value becomes an alias besides `: alias`.
  > The `Alias` component is written by the evaluation of $c$, not by the parser, so re-evaluating $c$ after an edit replaces it, and the parsed `Call` stays as the input that evaluation reads (`WF-Kind`).
- **[findIn / nsIn] Member and Segment Lookup:**  
  $$
  \text{findIn}(B, n) = \text{the } e \in \text{Block}(B) \text{ with } \text{Name}(e) = n
  $$
  $$
  \text{nsIn}(B, s) = \alpha(e) \quad \text{if } \text{findIn}(B, s) = e \land \text{Namespace} \in \text{Flags}(\alpha(e))
  $$
  > **In Plain English:** `findIn` searches inside a specific block for the item named $n$; there is at most one (`WF-Unique`).
  > `nsIn` does the same but verifies that the found item is actually a namespace (even if reached through an alias).
- **[R-Unqual] Unqualified Lookup:**  
  $$
  \text{Walks the scope chain } \sigma(e, \tau) = \langle B_0, B_1, \dots, R_E, R_{E_1}, \dots, R_{E_m}, R_\varepsilon \rangle \text{ outward, returning the first binding matching } \text{Name}\text{; } E = \text{LevelOf}(e)\text{, and } E_1, \dots, E_m \text{ is } \text{View}_\tau(E) = \{E' \in \text{Below}(E) \mid \text{Targets}(E') = \varnothing \lor \tau \in \text{Targets}(E')\} \text{ by decreasing rank.
  A root } R_{E_i} \text{ matches only namespaces; two of equal rank matching is ambiguous.}
  $$
  > **In Plain English:** When you refer to a bare name like `x`, the compiler checks your current local block first.
  > If it is not found, it checks the enclosing outer block (and, inside a function body, the function's parameters, `R-Param`), continuing outward to the root of your level ($R_E$, `L-Tower`): your file's root, or the block of the namespace made into a level that you are written in.
  > It then checks the roots of the levels below yours, nearest first, ending with the builtin block ($R_\varepsilon$, Part I §7).
  > Which levels count as below depends on the target $\tau$ being evaluated for (`T-Split`).
  > A level whose way down reaches only other targets is not seen, so under x86, looking down from `std` finds the members of x86's backend namespace: `machine.u1` names x86's type, and two backends never collide.
  > A level that reaches no target is seen under every one.
  > Only the namespaces at a lower level's root are found (`machine`, `compiler_impl`, `std`, `targets`).
  > For a namespace made into a level, the root is its own block, so its members are found, not the namespace.
  > Everything a lower level supplies is reached through its namespaces (`machine.u1`), and its other root declarations, such as the path an import reads, stay private to it.
  > Two levels of the same rank that both answer a name make it ambiguous, and the name is ill-formed.
  > The builtin block is the one lower root whose bare names are found too (`type`, `block`, `void`).
- **[R-Qual] Qualified Path Lookup:**  
  $$
  \text{Leading segment walks } \sigma(e)\text{; subsequent segments are sought strictly inside the resolved } \text{Block}.
  $$
  > **In Plain English:** When resolving a path like `math.vec2.x`, only the first name (`math`) is looked up across outer scopes.
  > Once `math` is found, `vec2` must be inside it, and `x` must be inside `vec2`.
- **[R-Param] Parameters Are Declared per Function:**  
  $$
  \frac{f : \tau = B \quad \text{FunctionInputs}(\alpha(\tau)) = \langle p_1, \dots, p_n \rangle}{f \text{ owns fresh copies } \langle p_1', \dots, p_n' \rangle \text{ that sit in } \sigma \text{ between } B \text{ and } \text{Parent}(f)}
  $$
  > **In Plain English:** A function type may be declared once and shared by many functions (`modifier_t` types every `std.types` modifier).
  > Each function declared with it gets its own copies of the type's parameters, and its body sees them as though they were declared just outside the body.
  > A parameter named in the function type's own return type (`(T: type) -> T`) refers to that parameter.
- **[R-Merge] Namespace Merging:**  
  $$
  \text{Multiple declarations of } \mathtt{namespace}\text{ with the same name in the same block merge their children in lexical order.}
  $$
  > **In Plain English:** You can re-open a namespace multiple times (but not any other construct like types or functions).
  > DOIR simply merges their contents together in the order they were written.
  > Imports merge into namespaces the same way (`I-Import`).
- **[R-Shadow] Inner Names Shadow Outer Ones:**  
  $$
  \text{findIn}(B_0, n) \text{ succeeds} \implies e \vdash n \Downarrow \text{findIn}(B_0, n) \quad \text{even if } \text{findIn}(B_k, n) \text{ also succeeds for } k > 0
  $$
  > **In Plain English:** A name declared in an inner block hides a name declared in an enclosing one, exactly as in most languages.
  > `R-Order` makes the inner binding visible to the whole inner block regardless of which line it is written on, so shadowing is not order-sensitive; the outer name is still reachable from any block that is not inside the inner one.
- **[R-Order] Block Order Independence:**  
  $$
  e \vdash n \Downarrow e' \text{ is independent of the relative declaration positions of } e \text{ and } e' \text{ within } \text{Block}(B)
  $$
  > **In Plain English:** Inside any given block, name resolution does not care what line an item was written on ($e \vdash n \Downarrow e'$ means "in context $e$, name $n$ evaluates to $e'$").
  > You can use a function or type before the line it is defined on; forward references and mutual recursion work naturally.
  > Lexical order matters only for store effects (`C-Order`); an import's names are visible to the whole block, like declared names (`I-Import`).
- **[R-Mangle] Namespaces as Symbol Prefixes:**  
  $$
  \forall e \text{ declared directly in namespace } N: \quad \text{SymbolName}(e) := \text{SymbolName}(N) \cdot \texttt{"."} \cdot \text{Name}(e)
  $$
  > **In Plain English:** Namespaces do not exist as data structures at runtime.
  > A symbol's ABI name is its namespace path joined with dots (`math` + `add` becomes `math.add`); its `Name` stays `add`, so lookup is unaffected.
  > A namespace made into a level adds no prefix: its members are named as though declared at a file root, so `x86_backend.std.integer.add` has the symbol `std.integer.add` (`I-Extern`).
  > `M-SymbolName` replaces the result.

---

## 4. Modules, Import, and Export

- **[I-Export] Cross-File Export Gating:**  
  $$
  \frac{M' \text{ imports } M \quad e \in M}{e \text{ visible in } M' \iff \text{Export} \in \text{Flags}(e)}
  $$
  > **In Plain English:** When another file imports your file, it can only see items marked with the `Export` flag.
  > All other declarations remain private to the file.
  > A higher level sees a lower level's root namespaces through the scope chain instead (`R-Unqual`), and the same gating applies to what it can reach inside them.
- **[I-ExportPath] Namespaces on an Export's Path:**  
  $$
  \frac{M' \text{ imports } M \quad e \text{ visible in } M' \quad N \text{ a namespace enclosing } e}{N \text{ resolves as a qualified-path segment in } M'}
  $$
  > **In Plain English:** An unexported namespace that contains exports (like `std` or `std.types`) can still be named in a path to reach them, but its unexported members stay hidden.
- **[I-ExportNS] Namespace Export Propagation:**  
  $$
  \frac{\text{Export} \in \text{Flags}(N) \quad \text{Namespace} \in \text{Flags}(N) \quad e \text{ in subtree of } N \quad \text{no ancestor } a \text{ on path } N \to e \text{ (including } e\text{) has } \text{Internal} \in \text{Flags}(a) \text{ without an inner } \text{Export}}{\text{Flags}(e) := \text{Flags}(e) \cup \{\text{Export}\}}
  $$
  > **In Plain English:** If you mark a namespace as exported, every declaration inside that namespace is automatically exported as well, unless marked `internal`.
  > Marking a declaration or nested namespace `internal` stops export propagation for itself and its subtree; an explicit inner `export` inside an `internal` namespace re-enables export for that declaration or sub-namespace (`I-ExportPath`).
- **[I-Import] Import Yields a Finished File:**  
  $$
  \mathrm{std.import}(p) \text{ evaluates file } p \text{ to completion (its semantic analysis and all of its comptime, imports included) and freezes it, then adds an alias in the enclosing scope for every name } p \text{ makes visible; a namespace whose name already names a namespace merges into it (R-Merge), recursively.}
  $$
  > **In Plain English:** An imported file arrives finished, as though it were the top of its own tower and ready for lowering: every modifier, attribute and other comptime effect it makes has already run, and the importer sees only the end result.
  > Its names are visible to every lookup in the enclosing scope, whatever line the import is on (`R-Order`), and a read of one of its entities is keyed by the entity alone, as a read of a frozen level is (`L-Freeze`).
  > Its types are frozen too, so the importer cannot modify them (`M-Freeze`); it makes a variant with `std.types.distinct_copy` instead.
  > A file is finished before anything reads it, so it cannot see its importer, and two files that import each other are a cycle (`Q-Cycle`).
  > A path is relative to the file that contains the import.
  > A file is loaded once in each level that imports it (`L-Tower`), so its comptime runs once per level; every import of it within one level, from any scope, adds aliases to the same entities.
  > Two levels that import one file get a copy each, with entities of their own: a backend file imported into two backend namespaces gives each backend its own types and bodies, live for its own target (`T-Live`) and invisible to the other (`L-Mono`).
  > Code that several levels must share as one set of entities is a level of its own that they all lower onto (`T-Device`), not a file they each import.
  > A name that already names the same entity is not a collision, so importing a file twice adds nothing.
  > Any other collision with a declaration in that scope is an error (`WF-Unique`).
  > An import inside a namespace places its names in that namespace.
  > Because namespaces merge, many files may each contribute to one namespace (`fp.pointer`, `fp.dynarray`, … under `fp`).
  > Levels below `std` cannot name `std.import`; what they have is `compiler.paste_file`, which is not an import (`I-Paste`).
- **[I-Paste] Early Include Pastes a File:**  
  $$
  \frac{\langle c : \_ = \mathrm{compiler.paste\_file}(p) \rangle \text{ at position } k \text{ of block } B}{\text{the declarations of file } p \text{ are parsed into } B \text{ at } k \text{, as if written there}}
  $$
  > **In Plain English:** `compiler.paste_file` copies a file into the block that names it; it does not import it.
  > The pasted declarations are the includer's own: they belong to its level (`L-Tower`), run in its lexical comptime order and freeze with it (`C-Order`, `L-Freeze`), may modify and be modified by the declarations around them, and are read by the scan like any other line (`L-Scan`).
  > Nothing is evaluated or frozen separately and no aliases are added, so pasting one file twice into a block declares its names twice (`WF-Unique`).
  > At level scope the scan pastes the file before ascent, so there the path must be a name bound to a string literal.
  > This is how a backends file composes its four orthogonal layers (`reference/architecture.doir`, `reference/abi.doir`, `reference/operating_system.doir`, `reference/format.doir`) into one target namespace (`OS-Target`).
  > It is a bootstrap name (`H-Boot`): wherever `std` can be named, `std.import` gives a finished, separately compiled file instead (`I-Import`).
- **[I-Language] Foreign-Language Frontends, `libparse` CSTs, and LSP Delegation (`compiler.levels.bind_frontend`):**  
  $$
  \frac{\mathrm{bind\_frontend}(f, n) \;\lor\; \mathrm{bind\_peg\_frontend}(n, g, f) \;\lor\; \text{host C-API hook } (n, f) \qquad \big(\mathtt{language}\ \texttt{"}n\texttt{"}\ \{\ \text{text}\ \} \text{ at } k \text{ in } B \;\lor\; \text{file matching } \mathrm{bind\_frontend\_extension}(\text{ext}, n)\big)}{\text{frontend } n \text{ populates ECRS CST/diagnostics (24..28) and constructs IR directly into } B \text{ through } \mathtt{compiler.builder} \text{ (IR-Build, S-Error)}}
  $$
  > **In Plain English:** Foreign-language frontends — both embedded `language "name" { ... }` blocks and standalone files matched by extension (`compiler.levels.bind_frontend_extension("ext", "name")`, registered in `builtin.doir` or a project build script) — are ordinary pluggable frontends emitting directly into ECRS without round-tripping through DOIR source text.
  > Under `P-Full` (keeping `P-Core` free of parser-generator dependencies), frontends register in any of three forms:
  > 1. **Declarative PEG/Pratt grammar + pure-DOIR CST lowerer (`compiler.levels.bind_peg_frontend(name, peg_source, lower_fn)`):** `libparse` compiles and caches the committed PEG (`^` cuts, `~label(...)` recovery) + Pratt grammar, parses with early error recovery and incremental subtree reparsing, and materializes a lossless Green/Red CST plus diagnostics/quick-fixes directly into DOIR's ECRS store under pinned IDs `24..28` (`AT-Core`). The JIT-compiled pure-DOIR `lower_fn` then walks that CST via `compiler.attributes` and emits DOIR IR through `compiler.builder`, turning `error`/`missing` CST nodes into `compiler.error_type` bindings (`S-Error`).
  > 2. **Raw-byte pure-DOIR frontend (`compiler.levels.bind_frontend(fn, name)`):** receives the raw UTF-8 byte slice, target block, and insertion position, optionally writing the same ECRS CST/diagnostic components (`24..28`) alongside `compiler.builder` IR.
  > 3. **Native host C-API frontend hook (`libdoir`):** allows native host embedders to register external frontends (such as C/C23 parsers) under the same dispatch and ECRS CST/IR contract.
  >
  > Because `libparse` CSTs and lowered IR coexist in one ECRS store with `AT-Source` spans, `doir lsp` serves **syntax-side features** (incremental reparse, example-based `bad -> good` diagnostics and quick-fixes, semantic tokens, folding, selection ranges, syntax symbols) generically via `libparse`'s editor query layer, and **semantic-side features** (comptime hover, deduced types, go-to-definition, type-definition, references, rename, signature help, type-directed completions) generically via DOIR's query engine and `S-Error` recovery (with an optional per-frontend formatting hook).
  > Naming an unregistered language is a compile error with a hint naming `bind_frontend`.
- **[I-Extern] Bodyless Declarations Are Prototypes:**  
  $$
  \frac{f : \text{FunctionType} \quad \text{val}(f) = \{\text{FunctionReturn}, \text{Valueless}\}}{f \text{ is callable; a call to it calls the definition bound to it}}
  \qquad
  \frac{g : \text{pointer}(T) \text{ at root/namespace scope} \quad \text{Valueless} \in \text{Flags}(g)}{g \text{ is a comptime pointer to an external global data symbol } \text{SymbolName}(g)}
  $$
  $$
  \text{bound to: the host (H-Hook); else the library it was loaded from (FP-Load); else its native body, under an intrinsic } \mathtt{std} \text{ (T-Intrinsic)}; \text{ else, for target } \tau\text{, the definition with the same } \text{SymbolName} \text{ in } \text{LevelOf}(f) \text{ or a level of } \text{View}_\tau(\text{LevelOf}(f)) \text{ (R-Unqual), lowest rank first; else the linker}
  $$
  > **In Plain English:** Naming a function with a type but no body is how DOIR refers to a function it does not define.
  > Likewise, a valueless declaration of a pointer type `pointer(T)` at root or namespace scope (outside an aggregate type body) declares an external global data symbol (`I-Extern`) whose address is a comptime pointer to `T`.
  > External global prototypes support `std.symbols.set_symbol_name` (`M-SymbolName`), `std.static.load_from_library` (`FP-Load`), and `std.static.thread_local` (`Flags.ThreadLocal`, `MEM-TLS`); backends supply optional `compiler_impl.load_extern_address` and `compiler_impl.load_extern_thread_local_address` hooks (`T-Optional`).
  > A host hook is supplied by the compiler.
  > Otherwise the prototype binds to a definition with the same symbol name in its own level or one below it that is visible under the target being lowered for (`R-Unqual`): a backend supplies `std.integer.add` by declaring `std : namespace = { integer : namespace = { add : ... = { ... } } }` in its namespace, whose symbol is also `std.integer.add` (`R-Mangle`), so each target binds its own.
  > The lowest-ranked definition wins, the one nearest the target, so a portable body written higher up is a default the target can replace.
  > That is how `standard.emulated.doir` works: it gives `std` a software body for each prototype it can write over a few primitives, each renamed to its prototype's symbol (`M-SymbolName`), and a backend that defines the same name replaces it without either naming the other.
  > A definition passed over is not lowered for that target, so the symbol is defined once; two definitions of equal rank are ambiguous, as in `R-Unqual`.
  > The definition's type must be equivalent to the prototype's (`S-Struct`).
  > With no definition anywhere, the symbol is left for the linker, so calling one whose body never appears is a link error, not a compile error.
  > An implementation with `std` built in binds each `std` prototype to its own native body before looking at any level (`T-Intrinsic`).

---

## 5. Type Identity & The Modifier Discipline

- **[S-Struct] Structural Equivalence:**  
  $$
  T_1 \sim T_2 \iff \langle \text{size}, \text{align}, \text{unique} \rangle(T_1) = \langle \text{size}, \text{align}, \text{unique} \rangle(T_2) \;\land\; \text{shape}(T_1) \approx \text{shape}(T_2)
  $$
  $$
  \begin{aligned}
  \text{base} &\approx \text{base} \\
  \text{PointerInformation}\langle k, p_1, n \rangle &\approx \text{PointerInformation}\langle k, p_2, n \rangle && \text{if } p_1 \sim p_2 \\
  \text{aggregate}\langle f_1..f_k \rangle &\approx \text{aggregate}\langle g_1..g_k \rangle && \text{if } \text{Flags} \cap \{\text{Packed}, \text{Union}, \text{Complex}\} \text{ agree and } \text{TypeOf}(f_i) \sim \text{TypeOf}(g_i) \\
  (p_1..p_k) \to r &\approx (q_1..q_k) \to s && \text{if } \text{Flags} \cap \{\text{RuntimeVariadic}\} \text{ agree, } \text{TypeOf}(p_i) \sim \text{TypeOf}(q_i)\text{, and } r \approx_\alpha s
  \end{aligned}
  $$
  where $r \approx_\alpha s$ holds when $r$ and $s$ refer to corresponding parameters $p_i$ and $q_i$ (identical parameter index, $\alpha$-equivalence), and otherwise when $r \sim s$.
  > **In Plain English:** DOIR uses structural typing.
  > Two types are interchangeable ($T_1 \sim T_2$) if they occupy the same number of bits, share the same alignment and uniqueness tag, and have the same shape all the way down: pointers and arrays point at interchangeable types with the same size; aggregates have interchangeable fields in the same order with the same layout flags; function types have interchangeable parameters and returns.
  > Parameter-dependent return types compare equal when they refer to the corresponding parameter index (such as `(T: type) -> T` and `(U: type) -> U`).
  > Shapes of different kinds never match, so a pointer never converts to `std.pointer_sized`, and `{ a: u32, b: u32 }` is not `{ x: u64 }`.
  > Field names and flags other than `Packed`, `Union`, `Complex`, and `RuntimeVariadic` do not count.
  > The relation is read coinductively, so a recursive type (`TF-Self`) compares equal to itself without being reported as a cycle (`Q-Cycle`).
  > Crossing between non-equivalent types is an explicit `std.reinterpret_bits`.
- **[S-Numeric] Integer, Signed, Float, BFloat, and ExtendedFloat Base Types:**  
  $$
  \text{base\_type}(s, a) \rightsquigarrow \langle s, a, 0 \rangle,\ \text{Integer} \qquad \text{signed\_base\_type}(s, a) \rightsquigarrow \langle s, a, \nu_{\text{signed}} \rangle,\ \text{Integer} \cup \text{Signed}
  $$
  $$
  \text{float\_base\_type}(s, a) \rightsquigarrow \langle s, a, \nu_{\text{float}} \rangle,\ \text{Float} \qquad \text{bfloat\_base\_type}(s, a) \rightsquigarrow \langle s, a, \nu_{\text{bfloat}} \rangle,\ \text{Float} \cup \text{BFloat} \qquad \text{extended\_float\_base\_type}(s, a) \rightsquigarrow \langle s, a, \nu_{\text{extfloat}} \rangle,\ \text{Float} \cup \text{ExtendedFloat}
  $$
  > **In Plain English:** Signedness and floating-point format are part of a type's identity: reserved discriminators keep `i64` apart from `u64`, `f64` apart from both, IEEE binary16 (`f16`) apart from bfloat16 (`bf16`), and 80-bit extended float (`f80`) apart from binary floats under `S-Struct`, so `std.pointer_difference` is distinct from `std.pointer_sized` and `f16` is distinct from `bf16` (converting only through `std.numbers.widen`, `truncate`, `float_convert`, or `std.reinterpret_bits`).
  > Operations that care (`std.is_less`, `std.divide`, `std.shift_right`, `std.numbers.widen`, `std.numbers.float_convert`) read the `Integer`, `Signed`, `Float`, `BFloat`, and `ExtendedFloat` flags of their operand type (§13).
- **[S-Field] Layout in Memory:**  
  $$
  \text{storage}(T) = \text{alignUp}(\text{size}(T), 8) \qquad \text{malign}(T) = \max(\text{align}(T), 8) \qquad \text{stride}(T) = \text{alignUp}(\text{storage}(T), \text{malign}(T))
  $$
  $$
  \frac{\text{Block}(T) = \langle f_1, \dots, f_n \rangle \quad \langle w_i, a_i \rangle = \begin{cases} \langle \text{size}(\text{TypeOf}(f_i)), 1 \rangle & \text{if Packed} \in \text{Flags}(T) \\ \langle \text{storage}(\text{TypeOf}(f_i)), \text{malign}(\text{TypeOf}(f_i)) \rangle & \text{otherwise} \end{cases} \quad o_1 = 0 \quad o_{i+1} = \text{alignUp}(o_i + w_i, a_{i+1})}{\text{offset}(f_i) = o_i \;(0 \text{ if Union}) \quad \text{align}(T) = \max(8, a_1, \dots, a_n) \quad \text{size}(T) = \begin{cases} \text{end} & \text{if Packed} \in \text{Flags}(T) \\ \text{alignUp}(\text{end}, \text{align}(T)) & \text{otherwise} \end{cases}}
  $$
  where $\text{end} = o_n + w_n$ for a struct, $\max_i w_i$ for a union, and $0$ for an aggregate with no fields.
  > **In Plain English:** The bit is the base unit of size: sizes, alignments and offsets are counted in bits.
  > Memory is addressed in bytes, so anything stored on its own occupies whole bytes: an unpacked `u1` field takes a byte and an array of `u1` has a stride of 8 bits.
  > Unpacked field offsets are calculated by taking where the previous field ended and rounding up to satisfy the alignment of the next field.
  > A packed aggregate is packed to the bit: each field takes exactly its `size` and starts where the previous one ended, with no padding between fields or at the end, so `{ a: u1, b: u2 }` packed has size 3 and `b` sits at bit offset 1.
  > Bit offsets count from the least significant bit of the aggregate read as an integer of its size, stored in `machine.byte_order`, so a field's offset means the same on either byte order.
  > Only the packed aggregate as a whole is rounded to bytes when it is stored, so an array of them still has a byte stride.
  > In a union, all fields overlap at offset 0.
  > An unpacked aggregate is aligned to its most-aligned field and padded at the end to a multiple of that alignment.
  > `std.types.set_alignment_bits(T, a)` raises a non-`Packed` type's alignment floor to a power-of-two byte multiple `a >= natural_align(T)` before level freeze (`M-Freeze`), propagating into `align(T)`, trailing struct padding, enclosing aggregate layout, and `S-Struct`; lowering below natural alignment or applying it to a `Packed` type is ill-formed.
  > Layout is computed from the flags whenever it is read, which is what lets `packed`, `union`, and explicit over-alignment compose uniformly.
  > A function type is never laid out (`TF-FnType`); its layout is $\langle 0, 0, 0 \rangle$.
- **[S-Assign] Assignment Destination Agreement:**  
  $$
  \frac{e \vdash f \Downarrow \phi \quad \rho = \text{FunctionReturn of the specialization of } \phi \text{ selected for } c \quad \text{TypeOf}(c) = \tau}{\langle c : \tau = f(\dots) \rangle \text{ well-typed} \iff \rho \sim \tau}
  $$
  > **In Plain English:** When assigning the result of a function call to a binding $c$ of type $\tau$, the type returned by the function ($\rho$) must be structurally equivalent to $\tau$.
- **[S-Error] Poison Error Type (`compiler.error_type`):**  
  $$
  \forall T:\quad \mathtt{compiler.error\_type} \sim T \;\land\; T \sim \mathtt{compiler.error\_type} \quad \text{(suppresses cascading S-Struct, S-Assign, and V-Literal diagnostics)}; \qquad \exists e.\ \text{TypeOf}(e) = \mathtt{compiler.error\_type} \implies \text{codegen refused}
  $$
  > **In Plain English:** `compiler.error_type` is a Level-0 poison sentinel type enabling resilient semantic analysis and IDE responsiveness over incomplete or broken code.
  > Both the core semantic engine (on resolution, literal, or call-typing failures) and `I-Language` frontends (when lowering `libparse` `error`/`missing` CST nodes alongside `compiler.builder.report_diagnostic`) may type a broken binding as `compiler.error_type`.
  > `compiler.error_type` silently satisfies structural equivalence (`S-Struct`), assignment agreement (`S-Assign`), and call-argument checks so downstream bindings keep resolving and typechecking for LSP hover, go-to-definition, and completion without cascading secondary diagnostics.
  > Poison is never recoverable at comptime: any build containing an error diagnostic or poisoned binding always refuses final lowering and emission.
- **[M-Flag] In-Place Modifier Application:**  
  $$
  \frac{e \vdash a \Downarrow t \quad t : \text{TypeDefinition} \quad \mu \text{ has flag } f_\mu}{\langle c : \text{type} = \mu(a) \rangle \rightsquigarrow \text{Flags}(t) := \text{Flags}(t) \cup \{f_\mu\}; \quad \text{Alias}(c) := t \ \text{(A-Bind)}}
  $$
  > **In Plain English:** When you apply a modifier function $\mu$ (like making a type packed or immutable), the compiler attaches that flag directly to the existing type entity.
  > A read at position $k$ sees exactly the applications written before $k$ (`C-Order`, `M-Lexical`), even when a forward reference evaluates a later line first (`R-Order`), so intra-level modifier applications are recorded in a declaration-ordered effect log ⟨position, effect⟩ rather than overwriting the flags.
  > At level freeze (`M-Freeze`), the log is folded once into the static `Flags` component.
  > The call is consumed and $c$ becomes nothing more than another name for the modified type.
  > A modifier changes the entity, not which entity a name denotes, so a flag reaches every name of the type, including every use of a memoized former result (`TF-Memo`): inside `std`'s level, applying `std.types.read_only` to the result of `std.types.pointer(std.u8)` would make `std.byte_pointer` immutable, and above it the same call is ill-formed because the type is frozen (`M-Freeze`).
  > Only `Packed`, `Union`, `Complex`, and `RuntimeVariadic` take part in `S-Struct`.
  > To flag a variant, make it distinct first: `ro : type = std.types.distinct_copy(std.byte_pointer)`, then `_ : type = std.types.read_only(ro)`; converting between the two is then an explicit `std.reinterpret_bits`.

  | Modifier                        | Flag $f_\mu$        |
  | ------------------------------- | ------------------- |
  | `std.types.always_comptime`     | `AlwaysComptime`    |
  | `std.types.never_comptime`      | `NeverComptime`     |
  | `std.types.union`               | `Union`             |
  | `std.types.packed`              | `Packed`            |
  | `std.types.complex`             | `Complex`           |
  | `std.types.read_only`        | `ReadOnly`          |
  | `std.functions.always_inline`   | `Inline`            |
  | `std.functions.never_inline`    | `NeverInline`       |
  | `std.functions.always_inline_recursively` | `Flatten` |
  | `std.functions.mark_terminator` | `Terminator`        |
  | `std.functions.runtime_variadic` | `RuntimeVariadic`  |
  | `std.static.thread_local`       | `ThreadLocal`       |

  A type carrying both `AlwaysComptime` and `NeverComptime`, or both `Inline` and `NeverInline`, is ill-formed; `std.types.complex` requires an unpacked non-union two-field aggregate whose two fields share one `Float` type, and `std.functions.runtime_variadic` requires a function type whose last parameter has type `pack`.
  Not flag modifiers: the constructors `std.types.pointer`, `std.types.array`, `std.types.function_pointer` (`M-Ctor`) and `std.types.distinct_copy` (`M-Distinct`), `std.types.set_alignment_bits` (`S-Field`), `std.types.set_attribute_id` (`AT-Id`), `std.symbols.set_symbol_name` (`M-SymbolName`) and `std.functions.load_from_library` (`FP-Load`).
- **[M-SymbolName] Renaming Is an In-Place Mutation:**  
  $$
  \frac{e \vdash a \Downarrow f \quad e \vdash n \Downarrow s}{\langle c : \_ = \mathrm{std.functions.set\_symbol\_name}(a, n) \rangle \rightsquigarrow \text{SymbolName}(f) := s; \quad \text{Alias}(c) := f}
  $$
  > **In Plain English:** Like every modifier, `set_symbol_name` mutates the function it is given (`M-Alias`) rather than making a renamed copy, and its result is only another name for that function.
  > The new name replaces the `R-Mangle` symbol and takes strict precedence over any `SYM-Mangle` hook (own or inherited), which is how an `I-Extern` prototype inside a namespace binds to a C symbol such as `realloc`.
- **[SYM-Mangle] Scoped Pure-DOIR Symbol Mangler Overrides:**  
  $$
  \frac{\mathrm{SymbolName}(s) \text{ absent} \quad \mathrm{effective}(s, \mathtt{mangler}) = \langle h, \mathtt{hook} \rangle \quad h(s) \Downarrow \text{name}}{\mathrm{PlacedSymbol.name}(s) := \text{name}}
  $$
  $$
  \frac{\mathrm{SymbolName}(s) \text{ absent} \quad \mathrm{effective}(s, \mathtt{mangler}) = \langle \bot, \mathtt{unmangled} \rangle}{\mathrm{PlacedSymbol.name}(s) := \mathrm{Name}(s)}
  $$
  > **In Plain English:** Any namespace, function, static allocation, or external prototype may override how its ABI symbol name is formed via `std.symbols.set_mangler(target, hook)` or reset an inherited mangler back to plain unmangled C linkage via `std.symbols.set_unmangled(target)` (pinned core attribute ID `37`, inheritable under `AT-Inherit`).
  > `hook` is either a comptime function `(entity: compiler.entity) -> compiler.byte_pointer` or a namespace exporting a `mangle` function of that signature.
  > During section placement (`place_sections`), every placed declaration without an explicit `SymbolName` (`M-SymbolName`) runs its nearest effective mangler hook deterministically through the active comptime host (`H-Det`) to produce `PlacedSymbol.name`; an explicit `set_symbol_name` always wins.
- **[M-Distinct] Uniqueness Is Constructed:**  
  $$
  \frac{e \vdash a \Downarrow t' \quad t = \alpha(t') \quad c, \nu \text{ fresh}}{\mathrm{std.types.distinct\_copy}(a) \rightsquigarrow \text{TypeDefinition}(c) := \langle \text{size}(t), \text{align}(t), \nu \rangle;\ \text{Pointer}(c) := \text{Pointer}(t);\ \text{Flags}(c) := \text{Flags}(t);\ \text{Block}(c) := \text{copies of } \text{Block}(t)}
  $$
  > **In Plain English:** `std.types.distinct_copy` is a type constructor.
  > It reads through aliases to the real type $t$, leaves $t$ untouched, and returns a brand-new type with the same fields, flags and layout but its own discriminator ($\nu$), so `S-Struct` no longer considers it equivalent to $t$.
  > For example, `id : type = std.types.distinct_copy(std.pointer_sized)` makes a distinct pointer-sized type without affecting `std.pointer_sized`.
  > Producing a fresh type is the whole point, so `distinct_copy` is exempt from `TF-Memo`: two calls with the same argument give two distinct types.
  > A former that wants one unique type per argument calls `distinct_copy` inside its own body, and `TF-Memo` on that former keeps it to one call per argument.
- **[M-Freeze] Level Freeze Invariant:**  
  $$
  \text{Once } \text{cmp}(n) \text{ terminates, } \text{Flags}(t) \text{ and the layout of every level-}n\text{ type } t\text{, and the members of every level-}n\text{ overload set (TF-Overload), are permanently frozen.}
  $$
  > **In Plain English:** Once the compile-time analysis of a level completes, type definitions are locked.
  > No further flags or struct layout changes can be made, and no overload set gains members; a modifier or `add_overload` applied from a higher level to a frozen entity is ill-formed.
  > An imported file's types freeze the same way once its comptime finishes, so its importer cannot modify them either (`I-Import`).
  > New entities a higher level creates — specializations, former results — belong to that higher level (`L-Tower`), so they are not frozen yet.
- **[M-Ctor] Type Constructors:**  
  $$
  \frac{e \vdash a \Downarrow t' \quad t = \alpha(t') \quad t : \text{TypeDefinition} \quad c = \text{the former result for } t \text{ (TF-Memo)}}{\begin{aligned} \mathrm{std.types.pointer}(a) &\rightsquigarrow \text{PointerInformation}(c) = \langle \text{pointer}, t, 0 \rangle;\ \text{TypeDefinition}(c) = \langle \text{size}(\mathtt{std.pointer\_sized}), \text{align}(\mathtt{std.pointer\_sized}), 0 \rangle \\ \mathrm{std.types.array}(a, n) &\rightsquigarrow \text{PointerInformation}(c) = \langle \text{array}, t, n \rangle;\ \text{TypeDefinition}(c) = \langle n \cdot \text{stride}(t), \text{malign}(t), 0 \rangle \\ \mathrm{std.types.function\_pointer}(a) &\rightsquigarrow \text{PointerInformation}(c) = \langle \text{function\_pointer}, t, 0 \rangle;\ \text{TypeDefinition}(c) = \langle \text{size}(\mathtt{std.pointer\_sized}), \text{align}(\mathtt{std.pointer\_sized}), \nu_{\text{fn}} \rangle \\ \mathrm{std.types.vector}(a, n) &\rightsquigarrow \text{PointerInformation}(c) = \langle \text{vector}, t, n \rangle;\ \text{Flags}(c) \supseteq \{\text{Vector}\};\ \text{TypeDefinition}(c) = \langle n \cdot \text{size}(t), \text{nextPow2}(n \cdot \text{size}(t)), \nu_{\text{vec}} \rangle \end{aligned}}
  $$
  > **In Plain English:** Type constructors do not modify the input type $t$; they return the type built from it, creating it on the first call and returning the same entity on every later call with the same arguments (`TF-Memo`).
  > That type is an ordinary type definition with a pointer-sized layout (pointer) or $n$ strided elements (array), so pointers to pointers are legal and `S-Struct` can compare it.
  > Because the result is shared, a modifier applied to it applies to every use of it (`M-Flag`).
  > `function_pointer` takes a function type and carries the reserved discriminator $\nu_{\text{fn}}$ (`FP-Type`).
- **[M-Idempotent] Modifier Idempotence:**  
  $$
  \mu(\mu(t)) = \mu(t) \quad \text{for every flag modifier } \mu
  $$
  > **In Plain English:** Applying the same flag modifier multiple times has the exact same effect as applying it once.
- **[M-Lexical] Lexical Application Timing:**  
  $$
  \text{Flags}(t) \text{ expands in declaration order during comptime evaluation.}
  $$
  > **In Plain English:** Type modifiers take effect step-by-step from top to bottom.
  > A compile-time query will only see the modifiers that were written above it in the source file (`L-Freeze`).
- **[M-Alias] Modifier Alias Transmission:**  
  $$
  \mu(a) \text{ where } \alpha(a) = t \rightsquigarrow \text{mutates } t\text{, not } a
  $$
  > **In Plain English:** If you modify an alias, you are actually modifying the underlying real type that the alias points to.
  > This has no exceptions; `std.types.distinct_copy` is a constructor, not a modifier (`M-Distinct`).
- **[M-Commute] Modifier Commutativity:**  
  $$
  \mu_1 \circ \mu_2 = \mu_2 \circ \mu_1 \quad \text{for flag modifiers}
  $$
  > **In Plain English:** The order in which you apply flag modifiers does not matter: applying flag A then flag B produces the exact same result as applying flag B then flag A.
  > This includes the layout flags `Packed` and `Union`, because layout is derived from the final flag set (`S-Field`).
- **[M-Impure] Modifier Impurity:**  
  $$
  \text{Pure} \notin \text{Flags}(\mu) \quad \text{for every modifier } \mu
  $$
  > **In Plain English:** Modifiers produce store effects inside the compiler's declaration log.
  > The compiler is never allowed to optimize them away as "dead code."

---

## 6. Values, Duplication & Type Formers

- **[V-Literal] Literal Typing:**  
  $$
  \frac{\langle c : \tau = k \rangle \quad k \text{ a constant}}{\tau \ne \_ \quad \text{and } k \text{ fits } \alpha(\tau) \text{ as below}}
  $$
  > **In Plain English:** A literal takes the type written on its declaration, which must be written (not `_`).
  > - An integer or character literal fits an integer type (any base type without `Float`) of $n$ bits if it is non-negative and below $2^n$ (with a `Signed` type reading the bit pattern as two's complement, so `0xFF : i8` is −1), or if it is a negative integer literal `-m` whose value fits in a `Signed` $n$-bit type (`-2^{n-1} <= -m <= 0`).
  >   Negative integer literals are rejected on unsigned integer types.
  >   A character's value is its Unicode code point.
  > - A float literal fits only a `Float` type and is rounded to the nearest representable value, ties to even.
  > - A string or raw string literal fits a pointer to an 8-bit type; its value is a pointer to its UTF-8 bytes followed by a zero byte (`MEM-String`).
  >   A raw string has no escapes.
  > - No literal fits a pointer otherwise, an aggregate, or a function type; the null pointer is `std.pointers.null`.
- **[V-NoImplicitCopy] Naming a Binding is Not Copying:**  
  $$
  \frac{T \not\equiv \text{alias} \quad v \text{ is a binding identifier}}{\langle x : T = v \rangle \rightsquigarrow \text{ill-formed}}
  $$
  > **In Plain English:** You cannot duplicate a value just by re-assigning it to another variable name (`x : i32 = y` is an error).
  > If you just want an alternative name, use `x : alias = y`.
  > If you want an actual copy in hardware, you must explicitly call `std.copy()` or `std.move()`.
- **[V-Copy / V-Move] Value Duplication:**  
  $$
  \mathrm{std.copy}(v) \rightsquigarrow \text{fresh binding } c \text{ with fresh } \text{VirtualRegister}_\tau(c) \text{ per lowered target } \tau; \quad v \text{ remains live}
  $$
  $$
  \mathrm{std.move}(v) \rightsquigarrow \mathrm{std.copy}(v); \quad \text{any read of } v \text{ reachable along a control-flow path after the move is ill-formed}
  $$
  > **In Plain English:** 
  > - `std.copy`: Duplicates the value into a brand-new binding.
  >   The original variable $v$ remains valid and can still be used.
  >   A copy of a comptime value folds, so the new binding is comptime and gets no virtual register (`REG-Virt`); the fresh register is for an emitted copy.
  > - `std.move`: Copies the value and ends the original along all subsequent reachable control-flow paths.
  >   Verification uses CFG-aware forward may-be-moved dataflow: moving $v$ in one branch of `std.if` leaves $v$ live in the mutually exclusive branch, reading $v$ after a join where any live incoming path moved $v$ is an error, moving an outer binding inside a loop body fails on the loop back-edge, and moving a loop-local binding succeeds because each iteration binds it afresh.
- **[TF-Construct] Aggregate Type Callability & Value Projection:**  
  $$
  \frac{T : \text{TypeDefinition} \quad \text{Block}(T) = \langle f_1, \dots, f_n \rangle \quad \text{TypeOf}(a_i) \sim \text{TypeOf}(f_i)}{T(a_1, \dots, a_n) : T}
  $$
  > **In Plain English:** Every struct type automatically acts as a constructor function.
  > If you call the type name and pass values matching its fields in order, it returns a new instance of that struct.
  > A union is constructed from one value for its first field.
  > An aggregate value is handled whole: it can be stored, loaded, copied, passed and returned, and it folds when all its fields are comptime.
  > Its fields and elements can be read or functionally updated by value at both comptime and runtime using `std.extract_field(agg, field)`, `std.insert_field(agg, field, value)`, `std.extract_element(arr, index)`, and `std.insert_element(arr, index, value)` (in addition to pointer projection through memory via `RF-FieldPtr`).
- **[TF-Name] A Type Position Names a Binding:**  
  $$
  \frac{\langle x : \tau = v \rangle \text{ is a declaration} \quad \tau \notin \{\text{Identifier}, \text{FunctionType}\}}{\text{ill-formed}}
  $$
  > **In Plain English:** A constructed type is produced by a comptime call and bound to a name before it is used: `u8_pointer : type = std.types.pointer(std.u8)`, then `p : u8_pointer = ...`.
  > A former call written in a type position is a second syntax for a call that is already an ordinary call, and a parameter line containing one names a type the reader cannot look up.
  > Anything the name cannot carry — a range, an alignment, "is an aggregate" — is asserted in the body (`DG-Assert`), and so is a parameter type built from another parameter, which deduction then reads (`D-Assert`).
- **[TF-FnType] Only Functions Have Function Types:**  
  $$
  \frac{\alpha(\text{TypeOf}(e)) \text{ is a function type}}{\text{val}(e) \supseteq \{\text{FunctionReturn}\} \text{ (a definition or prototype)} \;\lor\; e : \text{Alias}}
  $$
  > **In Plain English:** A function type is the type of function declarations and nothing else.
  > A field, a literal, or a call result cannot have a function type; a function held as a value is a `std.types.function_pointer` (`FP-Type`).
  > A call that hands back a function (`bind_arguments`, `set_symbol_name`, `from_entity`) binds its destination as an alias of that function (`A-Bind`), so it is still a function declaration.
  > A parameter is bound the same way: a function passed to a deduced parameter (`std.functions.address(f)`, `set_symbol_name(f, n)`) is comptime (`C-FnType`) and its parameter is a comptime parameter, so the call folds, is inlined, or keys a specialization (`C-Specialize`), and in each case the parameter is another name for `f`.
  > A function passed where it would have to be a runtime operand — to a bodyless machine primitive, or through a function pointer — is ill-formed.
- **[TF-Memo] Former Results Are Memoized:**  
  $$
  \frac{g \neq \mathrm{std.types.distinct\_copy}}{\text{former}(g, a_1, \dots, a_n) = \text{former}(g, a_1', \dots, a_n') \iff a_i = a_i' \text{ for every } i}
  $$
  > **In Plain English:** Two former calls with the same arguments give back the *same* type entity, not two structurally identical ones, so `a : type = list(std.u8)` and `b : type = list(std.u8)` name one type.
  > This covers the builtin constructors (`pointer`, `array`, `function_pointer`) as well as formers written in DOIR.
  > Without this, `S-Struct` comparisons, attribute lookup, and `C-Specialize` keys would disagree about which type a generic instantiation is.
- **[TF-Local] Body Declarations Belong to Their Specialization:**  
  $$
  \frac{d \in \text{Block}(f) \quad f_{\text{spec}} \text{ a specialization of } f \text{ (C-Specialize, FP-Bind, F-Specialize)}}{f_{\text{spec}} \text{ holds its own fresh copy } d' \text{ of } d, \text{ with every reference to } f\text{'s bound parameters resolved in } d'}
  $$
  > **In Plain English:** Every specialization of a function gets its own copy of everything declared in its body, types included.
  > A struct declared inside a generic function is therefore a distinct type per specialization, with its fields typed by that specialization's arguments, and attributes set on it touch only that copy.
  > This is how a former declares a fresh type per argument: `owned(T)` declares `handle : type = { p : Tptr }` in its body, each `T` gets its own `handle`, and `TF-Memo` makes that one type per `T`.
  > A declaration in a non-generic body is copied once, so it is one entity, as anywhere else.
- **[TF-Self] Recursive Self-Type:**  
  $$
  \frac{t = \text{the type binding currently being constructed at the point of reference}}{e \vdash \mathrm{std.types.self} \Downarrow t}
  $$
  > **In Plain English:** Inside a struct declaration, `std.types.self` refers to the struct type itself.
  > This allows you to define recursive data structures like linked lists and binary trees through pointers to `self`.
  > A field of type `self` itself would make the layout depend on itself, which is a cycle (`Q-Cycle`).
  > Referencing it outside a type definition is ill-formed.
- **[TF-Overload] Overload Sets:**  
  $$
  \langle c : \mathtt{std.functions.overload\_set} = \mathrm{std.functions.create\_overload\_set}() \rangle \rightsquigarrow S \text{ fresh};\ \text{Overloads}(S) := \emptyset;\ \text{Alias}(c) := S
  $$
  $$
  \frac{e \vdash s \Downarrow S \quad e \vdash f \Downarrow g \quad g \text{ a function}}{\langle c : \mathtt{std.functions.overload\_set} = \mathrm{std.functions.add\_overload}(s, f) \rangle \rightsquigarrow \text{Overloads}(S) := \text{Overloads}(S) \cup \{g\};\ \text{Alias}(c) := S}
  $$
  $$
  \frac{e \vdash s \Downarrow S \quad V = \{g \in \text{Overloads}(S) \text{ at the call's position} \mid g \text{ is viable for } a_1, \dots, a_n\} \quad V_{\text{exact}} = \{g \in V \mid \text{no } p_i \text{ of } g \text{ bound to an argument has a type naming a parameter of } g\}}{s(a_1, \dots, a_n) \rightsquigarrow g(a_1, \dots, a_n) \text{ for the one } g \in V_{\text{exact}} \text{, or, if } V_{\text{exact}} = \emptyset\text{, the one } g \in V}
  $$
  > **In Plain English:** An overload set bundles several functions under one name.
  > `std.functions.create_overload_set()` makes an empty set, and the declaration receiving it becomes its name (`A-Bind`): `print : std.functions.overload_set = std.functions.create_overload_set()`.
  > `std.functions.add_overload(print, print_u8)` adds a function to it in place, like a modifier (`M-Flag`), and hands the set back.
  > Adding one function twice adds it once.
  > That name is what gets called: `print(x)` becomes a call to one member, and from then on every rule that reads the call's callee (`C-Call`, `C-Specialize`, `C-Inline`, `S-Assign`) reads that member.
  >
  > A member is **viable** when its written parameters take the call's arguments and, once `D-Deduce` has solved its deduced parameters from the arguments, each argument's type is equivalent to its parameter's (`S-Struct`).
  > Only the arguments select; the destination then deduces the chosen member's return as usual.
  > A member is **exact** for the call when every parameter an argument binds has a fixed type, one that names none of its parameters: `(v: std.u8) -> void` is exact, while `(T: deduced type, v: T) -> void` and `(T: type, v: T) -> void` are generic, and a `pack` parameter (`F-Pack`) counts as generic.
  > An exact viable member beats every generic one, so a set can hold a catch-all `print_any` and a `print_u8` and send a `std.u8` to the latter.
  > The call is ill-formed if no member is viable, or if two members tie for the best tier; a tie is reported at the call, not when the second is added.
  >
  > Additions take effect in declaration order: a call sees the members added above it (`M-Lexical`), and the members freeze with the set's level (`M-Freeze`), so a higher level cannot add to a set; it makes a set of its own whose members include the lower one's functions.
  > A set is a name, not a function: it has no address, specialization or symbol, so `std.functions.address`, `bind_arguments`, `set_symbol_name` and the function modifiers take a member, never the set, and its type is always-comptime.

---

## 7. Blocks, Control Flow, and Block Results

*(Rules `B-Inline`, `B-Scope`, `B-Result`, `B-Return`, `B-Label`, `B-Tail`, and `CFG-Edge` belong to the **Core Compiler Contract**; structured `B-If`, `B-Loop`, and `B-Defer` belong to the **Standard Library (`std`) Contract** and may be lowered by JIT-compiled DOIR passes over `compiler.builder` and `compiler.attributes`.)*

- **[B-Inline] Blocks as Values:**  
  $$
  \frac{c : \text{Call} \quad a \in \text{FunctionInputs}(c) \quad \text{TypeOf}(a) = \mathtt{block}}{c \text{ is inlined (C-Inline), and } B(a) \text{ runs in the caller's frame, its names resolved where } a \text{ was written}}
  $$
  > **In Plain English:** Control flow is a function call whose arguments are blocks bound to names.
  > A block is not a closure and captures nothing: it names the bindings around the line where it was written, so it can run only where those exist.
  > Every call that passes a block is therefore spliced into its caller, along with whatever it passes the block to.
  > An indirect call cannot pass a block (`FP-Call`), and a block cannot be stored.
- **[B-Scope] Block Scope:**  
  $$
  \frac{e \in \text{Block}(B)}{e \text{ is visible in } B \text{ and its children, and not in the block enclosing } B}
  $$
  > **In Plain English:** Names declared inside a block belong to that block.
  > A branch passed to `std.if` or a body passed to `std.while` may declare its own temporaries, and they disappear when the block ends.
- **[B-Result] `block_result` Is a Block's Value:**  
  $$
  \langle c : \tau = B \rangle \quad \mathrm{std.block\_result}(v) \in B \implies \text{Value}(c) = v
  $$
  > **In Plain English:** A block used as an expression produces the value given to `std.block_result`.
  > A block used only for its effects yields `std.nothing` (`WF-Void`).
  > `x : T = { ... }` is the same as `x : T = std.run_block(b)` with the block named `b`.
- **[B-Return] Early Return from a Spliced Block:**  
  $$
  \frac{B \text{ spliced by } \mathrm{ctrl} \quad \mathrm{std.return}(v) \in B}{\text{the enclosing function returns } v \text{ there; the rest of the splice is not executed}}
  $$
  > **In Plain English:** `std.return` inside a branch of `std.if` exits the whole function, not just the branch.
  > This is what makes guard clauses readable: `_ : void = std.if(bad, return_case, skip_case)` at the top of a function is a precondition written as code.
- **[B-If] Selection:**  
  $$
  \mathrm{std.if}(c, t, f) \rightsquigarrow \begin{cases} \text{the value } t \text{ yields} & c = 1 \\ \text{the value } f \text{ yields} & c = 0 \end{cases}
  $$
  > **In Plain English:** Both blocks yield values of the type the destination declares (`D-Return`); an `std.if` run for its effects is `_ : void = std.if(...)` with both blocks yielding `std.nothing`.
- **[B-Loop] Iteration Primitives:**  
  $$
  \mathrm{std.while}(\text{condition}, \text{body}) \rightsquigarrow \text{repeat: run condition; stop if it yields 0; run body}
  $$
  $$
  \mathrm{std.for}(\text{init}, \text{condition}, \text{step}, \text{body}) \rightsquigarrow \text{run init; repeat: run condition; stop if it yields 0; run body; run step}
  $$
  $$
  \text{body yields } \tau \neq \mathtt{std.nothing},\ n \text{ runs} \implies \begin{cases} \mathrm{std.while}/\mathrm{std.for} : \mathrm{std.types.array}(\tau, n) & n \text{ comptime (pure stack/SSA, no heap)} \\ \mathrm{std.collect\_while}/\mathrm{std.collect\_for} : \mathrm{pointer}(\tau) & \text{heap fat pointer (`std.fat\_pointers`), fail-fast OOM} \end{cases}
  $$
  > **In Plain English:** Loops take blocks, not inline expressions.
  > `condition` yields a `std.u1`, and `init` and `step` yield `std.nothing`.
  > `std.while` and `std.for` stay pure (never implicitly calling `std.os.heap`):
  > - A body yielding `std.nothing` makes the loop return `void`.
  > - A body yielding a value of type $\tau$ into an `array(τ, n)` destination returns one stack/SSA array value whose trip count must be comptime-known and equal to $n$ (so `std.while`, which has no `step`, only accepts `array(τ, 0)` with a comptime-false condition).
  >
  > Explicit heap collection uses `std.collect_while(condition, body)` and `std.collect_for(init, condition, step, body)` into a `pointer(τ)` destination (`D-Return`):
  > - They grow and return a standard `std.fat_pointers` heap allocation (`std.fat_pointers.size(p)` reads the count, `std.fat_pointers.free(p)` releases it, and a trailing NUL byte follows element $n - 1$).
  > - A disarmable `std.defer` frees the buffer automatically on `std.jump_to`, `std.return`, or unwind, preventing leaks on early loop exit.
  > - On allocation failure or overflow, collection stops immediately (fail-fast OOM), frees any partial buffer, and returns null.
  >
  > Each run of a block binds its declarations afresh (`SSA`), so nothing carries from one iteration to the next except memory: a loop mutates its counter through a stack cell (`std.stack.allocate` plus `std.pointers.store`), allocated before the loop (`MEM-Stack`).
  > Early exits (`break`/`continue`) are ordinary `std.jump_to` transfers to labels (`B-Label`).
- **[B-Defer] Block-Scoped Deferred Blocks (`lower_defers`):**  
  $$
  \frac{\mathrm{std.defer}(d) \text{ appears in block } B_k \text{ before terminator } t \text{ exiting scopes } B_k, \dots, B_j}{\text{lowering copies } \langle \_ : \mathtt{void} = \mathrm{std.run\_block}(d) \rangle \text{ in LIFO order immediately before } t}
  $$
  > **In Plain English:** `std.defer(d)` registers a `void`-yielding cleanup block `d` in the lexical block scope where the `std.defer` statement sits.
  > An explicit `lower_defers` pass (expressible as a DOIR `bind_pass` over the ECRS store, running before control-flow flattening) removes each `std.defer(d)` registration and splices `_ : void = std.run_block(d)` in reverse registration order (LIFO) immediately before every terminator that exits that scope:
  > - `std.block_result` / `compiler.block_result` unwinds only the current block's active defers.
  > - `std.jump_to(lbl)` unwinds every active defer scope strictly inside `lbl`'s enclosing block.
  > - Function- and process-leaving terminators (`std.return`, `tail`, `std.halt`, `std.os.process.exit`, and any custom `mark_terminator` call) unwind all active enclosing scopes in the function from innermost to outermost before running the terminator itself.
  > Because unwinding is fully lexical and lowered statically, `std.defer` carries zero runtime tracking overhead on normal paths, defers inside loop bodies clean up on every iteration, and a `defer` inside an unreached branch never runs.
  >
  > **First-Class Exception-Safe `std.defer`:** When a function registers at least one `std.defer(d)` and executes a potentially-throwing call while a defer is active (any indirect call, any imported call not marked `Flags.NoUnwind` via `std.symbols.mark_no_unwind`, or any defined DOIR call that transitively reaches one), `lower_defers` synthesizes an O(N) chain of cleanup landing pads using `std.unwind.enter_landing_pad()`, `std.unwind.resume(exc)`, `ExtraSuccessor`, and `UnwindLsda` (schema ID 35).
  > On targets that provide the optional unwind hooks (`compiler_impl.unwind_enter_landing_pad`, `unwind_resume`, `unwind_personality`, `unwind_resume_symbol`, `unwind_format_supported`, e.g., ELF64 Linux x86-64 using `__gcc_personality_v0` + `_Unwind_Resume` from `libgcc_s.so.1`, requiring no `libstdc++`), ELF emission generates `.eh_frame` (with callee-saved register CFI and PIC-safe relocations) and `.gcc_except_table` LSDAs so foreign C++ exceptions unwind DOIR frames and run active `std.defer` blocks in exact LIFO order before resuming propagation.
  > Targets that omit the unwind hooks (Mizu, ISO C11, freestanding/flat/hex, x86-32, comptime JIT) cleanly elide the unwind regions during lowering via `T-Optional`, and functions whose in-scope calls are all non-throwing (`std.*`, `compiler.*`, `Flags.NoUnwind`) emit zero landing pads, zero LSDA entries, and zero unwind runtime imports.
- **[CFG-Edge] Generic Extra CFG Successors (`ExtraSuccessor`):**  
  $$
  \frac{s : \text{ExtraSuccessor} \quad l \in \text{ExtraSuccessor}(s)}{l \in \mathrm{succ}(s) \text{ in lowering, dead-code elimination, and register allocation (REG-Phys)}}
  $$
  > **In Plain English:** A library pass (such as a zero-cost table-driven exception runtime or coroutine transform) may attach an `ExtraSuccessor` component naming a label `l` to a call or statement `s` in ECRS (`AT-Core`).
  > Lowering, dead-code elimination, and `assign_registers` treat `l` as a real control-flow successor of `s`, keeping `l`'s block reachable and keeping any binding used in `l` live across `s` — without baking any exception ABI or runtime semantics into the core compiler.
- **[B-Label] Labels and Jumps:**  
  $$
  \langle n : \mathtt{std.label} = \mathrm{std.place\_label}() \rangle \text{ marks its position as label } n; \quad \mathrm{std.jump\_to}(n),\ \mathrm{std.jump\_to\_if}(c, n) \text{ transfer to label } n \text{ in the same function}
  $$
  > **In Plain English:** Labels and jumps are the primitives backends build `std.if` and `std.while` from; programs above the machine use those instead.
  > A label is a declaration: `after : std.label = std.place_label()` marks its own position, and its name is the binding's name, so there is no separate name to pass and duplicates are ordinary duplicate declarations.
  > A jump takes the label itself, not an address: it may name a label before the line that places it (`WF-Order`), but only a label in its own function.
  > A label has no address at the `std` level; jumping through a computed address, such as a reloaded return address, is a backend's own instruction.
  > `std.label` is always comptime, so a label is consumed when the instruction is selected and never converted to runtime (`WF-ToRuntime`); labels, jumps and `std.halt` are `never_comptime`, so they are emitted even when every operand is constant (`C-Call`).
  > `jump_relative` and `jump_relative_if` count machine instructions, so only a backend can use them meaningfully.
  > A binding read after a label must be bound on every path that reaches the read (`WF-Order`).
  > The jump primitives return `void`.
- **[B-Tail] O(1)-Stack Tail Calls:**  
  $$
  \frac{\langle c : \tau = \mathtt{tail}\ f(\dots) \rangle \text{ in the body of } g}{c \text{ is a terminator (WF-Term): it is the last declaration of its block, } f\text{'s return type is equivalent to } g\text{'s (S-Struct), active defers run before } c \text{ (B-Defer), and } c \text{ returns } f\text{'s result from } g}
  $$
  > **In Plain English:** A `tail` call ends its block the way `std.return` does: `_ : _ = tail g(v)` runs any active defers in the caller, restores callee-saved registers, tears down the caller's frame, and transfers control to `g` via a guaranteed O(1)-stack sibling jump (`jmp rel32` / `jmp reg` on x86-64, `jumpTo` on Mizu).
  > Explicit `tail` is strict: if an O(1) sibling jump cannot be emitted — because outgoing stack arguments exceed the caller's incoming stack-argument area, the caller and callee have incompatible ABIs or `sret`/variadic contracts, or the call crosses a `T-Bridge` — the compiler rejects the call with a `B-Tail` error instead of silently falling back to `call` + `ret`.
  > Nothing may follow it in its block, and the callee must return the type the caller does.
  > Written in a spliced block, it leaves the function like an early `std.return` (`B-Return`); in an inlined function it ends the splice, whose value is the call's (`C-Inline`).
  > Outside a function body there is nothing to return from, so a `tail` call there is ill-formed.

---

## 8. Variadic and Defaulted Parameters

- **[F-Pack] A Pack Parameter Takes the Remaining Arguments:**  
  $$
  \frac{f : (p_1 : \tau_1, \dots, p_k : \tau_k, r : \mathtt{pack}) \to \rho \quad c = f(a_1, \dots, a_k, b_1, \dots, b_m)}{r \text{ binds the pack } \langle b_1, \dots, b_m \rangle \text{ at } c, \quad m \ge 0}
  $$
  > **In Plain English:** A function whose last parameter has type `pack` is variadic.
  > The arguments after the fixed ones form the pack, in order, and may have any types; each is still a named binding (`WF-Arg`).
  > The pack itself is always comptime — its size and its element types are known at every call site — while each element keeps its own stage, so a pack may carry runtime values.
  > In an emitted body an element is a parameter like any other (`C-RuntimeParam`): one of an always-comptime type or a function type is comptime, and any other is runtime.
- **[F-Access] Reading a Pack:**  
  $$
  \mathrm{std.packs.count}(r) = m \qquad \mathrm{std.packs.type\_of}(r, i) = \text{TypeOf}(b_i) \qquad \mathrm{std.packs.get}(r, i) \rightsquigarrow b_i, \quad i < m \text{ comptime}
  $$
  > **In Plain English:** All three are host hooks and fold.
  > `get` hands back element `i` itself — no copy (`V-NoImplicitCopy`) — so its destination becomes another name for that element, keeping the element's stage (`A-Bind`), and the index must be comptime.
  > A walk over a pack is therefore an inline recursion over a comptime index that unrolls (`C-Inline`, `C-Splice`), dispatching on `std.packs.type_of` per element; a pack's size is bounded by `IL-Pack`.
- **[F-Specialize] Variadic Functions Specialize per Pack Shape:**  
  $$
  f \text{ is generated once per distinct } \langle m, \text{TypeOf}(b_1), \dots, \text{TypeOf}(b_m) \rangle \text{ and the values of its comptime elements (C-Specialize)}
  $$
  > **In Plain English:** A pack's size and types are part of the call's type, so each shape gets its own body, as each type does under specialization; the elements are otherwise ordinary arguments, so those of comptime types key the specialization and the rest are passed as runtime operands, a comptime one converted to runtime first (`WF-ToRuntime`).
  > An indirect call cannot take a comptime-specialized pack (`FP-Call`): a function pointer has one fixed shape.
  > To interoperate with C variadics or compile a single body accepting runtime-typed trailing arguments (including via `std.types.function_pointer`), mark the trailing-`pack` function type with `std.functions.runtime_variadic` (`Flags.RuntimeVariadic`, `T-Optional`): calls marshal arbitrarily many runtime arguments under the target's C variadic ABI without per-shape specialization, and bodies traverse them through `std.variadic.{list, start, arg, copy, end}` (optional per backend, queried via `std.variadic.available()`).
- **[F-Forward] Forwarding a Pack:**  
  $$
  \frac{r : \mathtt{pack} \quad g \text{ variadic}}{g(a_1, \dots, a_j, r) \text{ passes } b_1, \dots, b_m \text{ as } g\text{'s remaining arguments}}
  $$
  > **In Plain English:** Handing a pack as the last argument of a call to another variadic function spreads it, so a wrapper can pass its extra arguments through unchanged.
  > A pack in any other position is an ordinary always-comptime value, which is how `std.functions.bind_arguments` and `std.meta.functions.bind_arguments` receive the arguments they bind.
- **[F-Default] Default Arguments:**  
  $$
  \frac{f : (\dots, p_i : \tau_i = k_i, \dots, p_n : \tau_n = k_n[, r : \mathtt{pack}]) \quad c \text{ passes only } p_1..p_{i-1}}{c \text{ behaves as if } k_i, \dots, k_n \text{ were declared as } \tau_i, \dots, \tau_n \text{ constants just above } c \text{ and passed}}
  $$
  > **In Plain English:** Only a run of trailing parameters (before a pack, if any) may have defaults, and a call omits a suffix of them.
  > A deduced parameter is never written at a call site, so the grammar gives it no default.
  > An omitted argument is exactly the literal or named constant, written out: comptime (`C-Constant`), typed by `V-Literal` (or the named constant's type), and treated like any constant: on a comptime parameter it keys the specialization of an emitted call (`C-Specialize`), and on a runtime parameter it would have to be converted to runtime, so a default on a runtime parameter is only usable by calls that fold or are inlined (`C-RuntimeParam`, `WF-ToRuntime`).
  > A function with both defaults and a pack cannot omit a default and still pass pack levels.

---

## 9. Function Pointers and Indirect Calls

- **[FP-Type] A Function Pointer Is Its Own Type:**  
  $$
  \mathrm{std.types.function\_pointer}(\textit{ft}) \rightsquigarrow p \quad \text{Pointer}(p) = \langle \textit{ft}, 0 \rangle \quad \text{unique}(p) = \nu_{\text{fn}} \quad \text{(M-Ctor)}
  $$
  > **In Plain English:** `std.types.function_pointer(ft)` builds a pointer-sized type that carries the function type it points at, under a discriminator no other pointer type uses.
  > Without the discriminator, `S-Struct` would treat a function pointer and a `byte_pointer` as the same field type.
  > Two function pointer types are equivalent exactly when their function types are (`S-Struct`).
  > It is the only runtime form of a function (`TF-FnType`).
- **[FP-Address] Taking a Function's Address:**  
  $$
  \mathrm{std.functions.address}(f) \rightsquigarrow v \quad \text{Flags}(v) \supseteq \{\text{Comptime}\} \quad \text{TypeOf}(v) = \mathrm{function\_pointer}(\text{TypeOf}(f))
  $$
  > **In Plain English:** A function is only callable by name.
  > To put it in a table, a struct field, or a variable, you take its address, which is a comptime value because the compiler already knows where the function lands.
  > Like any comptime value of an ordinary type, it is converted to runtime before an emitted call uses it.
- **[FP-Call] Indirect Calls Never Fold:**  
  $$
  \frac{c = \alpha(\text{Call}(e)) \quad \text{TypeOf}(c) = \mathrm{function\_pointer}(\textit{ft})}{\text{the call is emitted against } \textit{ft} \text{, with no specialization}}
  $$
  $$
  \frac{\text{the callee traces to } \mathrm{std.functions.address}(g)}{\text{the call is devirtualized to a direct call of } g}
  $$
  > **In Plain English:** A call names its callee with an identifier; when that identifier names a function pointer rather than a function, the call is indirect: a load and an indirect branch.
  > At an emitted call site it cannot be folded, because the target is a runtime address.
  > Inside a body the interpreter is already running (`C-Interpret`), a pointer whose comptime value is a function address is simply called.
  > The pointee's function type is fixed, so an indirect call specializes on nothing: it may not pass a pack (`F-Specialize`), a block (`B-Inline`), or any argument of an always-comptime type.
  > When the pointer provably came from `std.functions.address(g)`, the load is removed and the call becomes a direct one.
  > An indirect call is also the only way a lower level can still read an entity that `L-Erase` has retired, so the verifier must reject a call whose pointee entity has $\tau$ in its `Lowered` set for that target.
- **[ABI-Override] First-Class Scoped Calling-Convention ABI Overrides:**  
  $$
  \mathrm{effectiveAbi}(f) = \begin{cases} \mathrm{AbiOverride}(f) & \text{if directly attached to } f \\ \mathrm{AbiOverride}(\mathrm{TypeOf}(f)) & \text{if directly attached to } f\text{'s function type} \\ \mathrm{effectiveAbi}(\mathrm{Parent}(f)) & \text{walking lexical } \mathrm{Parent} \text{ chain} \\ \bot & \text{target default ABI} \end{cases}
  $$
  > **In Plain English:** An ABI is an ordinary first-class namespace entity following `reference/abi.doir`: it declares its own `compiler.assembler.*_registers` register classes (scoped to the ABI namespace rather than clobbering the target root's default profile) and its own `compiler_impl` calling-convention hooks (`prologue`, `epilogue`, `emit_return`, `load_spill`, `store_spill`, `load_stack_argument`, `call`, `call_indirect`, `tail_call`, `tail_call_indirect`, and optional `stack_allocate`).
  > Calling `std.functions.set_abi(target, abi_ns)` attaches pinned core attribute ID `36` (`AbiOverride`, inheritable under `AT-Inherit`) to a namespace, function declaration/prototype, or function type; `std.functions.reset_abi(target)` attaches `invalid_entity` to override an enclosing namespace back to the target's default ABI.
  > Register allocation builds and caches each ABI namespace's `RegisterProfile` independently, allocates each function under its own effective ABI, and computes exact per-call-site clobber masks from each callee's effective ABI so cross-ABI calls (e.g. System V AMD64 calling `preserve_xmm` and vice versa on `x86_64`) preserve every caller-live register accurately.
  > Emission dispatches frame/return/spill hooks through the function's effective ABI and direct/indirect call hooks through the callee's effective ABI.
  > Explicit `tail` calls (`B-Tail`) across mismatched caller and callee ABIs are rejected with a diagnostic because frame layouts, shadow space, and callee-saved register sets differ.
- **[ABI-Ptr] ABI-Carrying Function Types and Function Pointers:**  
  $$
  \textit{ft}_1 \sim \textit{ft}_2 \implies \mathrm{effectiveAbi}(\textit{ft}_1) = \mathrm{effectiveAbi}(\textit{ft}_2)
  $$
  $$
  \frac{\text{dest} = \mathrm{function\_pointer}(\textit{ft}) \quad \mathrm{std.functions.address}(f) : \text{dest}}{\mathrm{effectiveAbi}(\textit{ft}) = \mathrm{effectiveAbi}(f)}
  $$
  > **In Plain English:** A function type's effective ABI is part of its structural identity (`S-Struct`).
  > Consequently, `std.types.function_pointer(ft)` preserves `ft`'s ABI: assigning or passing a function pointer across incompatible ABIs, or taking `std.functions.address(f)` into a `function_pointer` whose ABI disagrees with `f`'s effective ABI, is a compile-time type error, and indirect calls (`FP-Call`) dispatch through the function pointer's ABI.
- **[FP-Bind] Naming One Specialization:**  
  $$
  \frac{f : (p_1 : \tau_1, \dots, p_k : \tau_k, q_1 : \sigma_1, \dots) \to \rho \quad a_i : \tau_i \text{ comptime}}{\mathrm{std.functions.bind\_arguments}(f, a_1, \dots, a_k) \rightsquigarrow f' : (q_1 : \sigma_1[p := a], \dots) \to \rho[p := a]}
  $$
  > **In Plain English:** `bind_arguments` binds the leading parameters of a function to comptime arguments — usually types, deduced ones included, since there is no call site to deduce them from, but values of any type may be bound — and gives back the specialization as an ordinary function entity: callable by name, and addressable by `std.functions.address`, which is how a type-erased container stores "end the lifetime of a `T`" as a hook.
  > The bound parameters disappear from its type.
  > Results are memoized like a former (`TF-Memo`), so specializing twice with the same arguments names one function, and when every bound parameter is a comptime parameter, the function `C-Specialize` would generate for a call with those arguments is that same entity.
  > Binding a runtime parameter (`C-RuntimeParam`) is the one way to build an ordinary value into a body: it is an explicit request, so the bound value is comptime in `f'`, which `C-Specialize` never makes on its own.
  > The destination becomes an alias of it (`A-Bind`).
  > The arguments are a pack (`F-Pack`); `std.meta.functions.bind_arguments` is the entity form.
- **[FP-Library] Loading a Dynamic Library:**  
  $$
  \frac{e \vdash p_1 \Downarrow s_1 \quad \dots \quad e \vdash p_m \Downarrow s_m \quad m \ge 1}{\langle c : \mathtt{std.library} = \mathrm{std.load\_library}(p_1, \dots, p_m) \rangle \rightsquigarrow \text{Alias}(c) := L_{\langle s_1, \dots, s_m \rangle} \text{ (memoized per list)}; \quad \text{the host loads the first } s_i \text{ it can}; \quad \text{every } \tau \in \text{Live}(c) \text{ records } \langle s_1, \dots, s_m \rangle \text{ as a dynamic dependency}}
  $$
  > **In Plain English:** `std.load_library("libsqlite3.so.0", "libsqlite3.so")` names a dynamic library (a `.so` or `.dylib`) by one or more candidate paths, tried in the order they are listed, and has two effects, one for each side of the build.
  > The paths are a pack (`F-Pack`) of comptime `std.null_terminated_string`s; an empty pack, or an element of another type, is ill-formed.
  > At comptime the host tries each path in turn and loads the first one it can into the compiler's own process, so code the interpreter runs can call the prototypes bound to it (`FP-Load`).
  > For the program, the call tells the linker that every target the call is live for (`T-Live`) loads the library dynamically, trying the same paths in the same order when it starts and keeping the first that loads; nothing is copied into the program.
  > With one path that is an ordinary dependency, such as an ELF `DT_NEEDED` entry; with several, the program's startup code tries them through the target's dynamic loader and fills the library's import slots (`FP-Load`) before `main` runs, and a program for which none loads reports the paths it tried and stops there.
  > Which path the compiler loaded says nothing about which one the program will: each side runs its own search, so a program built on one system finds its library on another.
  > Each path is handed as written to the host's loader and to the linker, so a bare name is found through each one's search path, and a program that targets several systems may list each system's name or pick them per target (`std.targets.compile_for`).
  > The result is a `std.library`, an always-comptime handle naming the library's entity, so it cannot be stored or converted to runtime (`MEM-Escape`).
  > Results are memoized by the list of paths, like a former (`TF-Memo`): loading the same list twice names one library and records one dependency.
  > The library stays loaded until the compiler exits; there is no unloading.
  > When the host can load none of the paths it is a compile error at the call, annotating each path with the loader's reason for refusing it, whose hint is to install the library or add the path it lives at.
  > A program's comptime answers now depend on a native library, so `H-Det` holds only as far as that library gives the same answers on every host.
  > `compiler.load_library` is the same operation for code below `std` (`H-Boot`), such as an operating system loading its C library (`OS-Target`).
- **[FP-Load] Binding a Prototype to a Library:**  
  $$
  \frac{e \vdash l \Downarrow L \quad e \vdash a \Downarrow f \quad \text{val}(f) = \{\text{FunctionReturn}, \text{Valueless}\}}{\langle c : \_ = \mathrm{std.functions.load\_from\_library}(l, a) \rangle \rightsquigarrow \text{Library}(f) := L; \quad \text{Alias}(c) := f}
  $$
  > **In Plain English:** `load_from_library` takes a library and a prototype, a function declared with a type but no body (`I-Extern`), and binds the prototype to the function of the same symbol in that library.
  > Like every modifier it mutates the function it is given (`M-Alias`) rather than making a copy, and its result is only another name for that function; it takes effect at its lexical position (`C-Order`), is never removed as dead code (`M-Impure`), and cannot touch a frozen declaration (`M-Freeze`).
  > The symbol looked up is the prototype's symbol name, its `R-Mangle` name unless `std.symbols.set_symbol_name` renamed it (`M-SymbolName`), which is how a prototype inside a namespace binds to a C function such as `sqlite3_open`; the name is read when the program is linked, so a rename before or after the load is the same.
  > From then on a call of the prototype by name calls the library's function, ahead of any definition a lower level or the linker would otherwise bind (`I-Extern`).
  > At comptime the host looks the symbol up in the copy it loaded (`FP-Library`), and a call the interpreter runs calls that address in the compiler's process (`C-Interpret`).
  > Such a call crosses into native code: each argument is passed in the host's C calling convention, a pointer pointing into comptime memory (`MEM-Comptime`), and a call whose parameter or result type has a different layout on the host than on the target (`H-Target`) is a compile error at the call, whose hint names the type.
  > For the program, the linker imports the symbol from the library for every target the prototype is live for (`T-Live`), through a slot filled when the program loads the library (a GOT or IAT entry, or one the startup code fills when `FP-Library` lists several paths), and a call of the prototype goes through that slot; `std.functions.address` of it gives the imported address.
  > So the prototype's type may not take a pack, a block or an always-comptime argument, since a native function has one fixed shape (`FP-Call`).
  > Binding the same prototype to the same library again changes nothing (`M-Idempotent`); binding it to a second library, or binding a function with a body, is ill-formed, a compile error at the call whose hint names the earlier library or the body.
  > A symbol the library does not define is a compile error at the call whose hint names the symbol and the library.
  > `std.meta.functions.load_from_library` is the entity form, and `std.functions.load_from_library` wraps it (`RF-Wrapper`); `compiler.load_from_library` is the same operation for code below `std` (`H-Boot`).

---

## 10. Comptime & Deduction

- **[C-Constant] Literals Are Comptime Values:**  
  $$
  \frac{e : \text{ConstantValue}}{\text{Flags}(e) := \text{Flags}(e) \cup \{\text{Comptime}\}}
  $$
  > **In Plain English:** A literal bound to a name is known at compile time by definition, so it carries `Comptime` like any other binding.
  > It is not special in any other way: `WF-Arg` requires it to be named before it is passed anywhere, and `WF-ToRuntime` requires it to be converted to runtime before an emitted call can use it.
- **[C-Call] Comptime Bubbling:**  
  $$
  \frac{e : \text{Call} \quad e \text{ not inlined (C-Inline)} \quad c = \alpha(\text{Call}(e)) \quad c : \text{FunctionReturn} \quad \textit{ft} = \alpha(\text{TypeOf}(c)) \quad \text{NeverComptime} \notin \text{Flags}(\textit{ft}) \quad \big(\text{AlwaysComptime} \in \text{Flags}(\textit{ft}) \lor \forall a \in \text{FunctionInputs}(e).\ \text{Comptime} \in \text{Flags}(a)\big)}{\text{Flags}(e) := \text{Flags}(e) \cup \{\text{Comptime}\}}
  $$
  $$
  \frac{e : \text{Call} \quad c = \alpha(\text{Call}(e)) \quad c : \text{TypeDefinition} \text{ an aggregate (TF-Construct)} \quad \forall a \in \text{FunctionInputs}(e).\ \text{Comptime} \in \text{Flags}(a)}{\text{Flags}(e) := \text{Flags}(e) \cup \{\text{Comptime}\}}
  $$
  > **In Plain English:** A call folds only if the callee resolves to a function entity, or to an aggregate type it constructs (`TF-Construct`), which folds exactly when every field value is comptime; a constructor's own type is `type`, so `AlwaysComptime` on it says nothing about its calls.
  > Its function type is marked `std.types.always_comptime`, or everything passed to it is known at compile time (types always are, by `C-Type`).
  > A function type marked `std.types.never_comptime` is never folded, even with all-constant arguments; its comptime arguments must be converted to runtime (`std.comptime_to_runtime`).
  > An indirect call through a function pointer never folds, because `c` carries no `FunctionReturn` value (`FP-Call`).
  > An inlined call is not folded as a whole; its body is spliced and each call in it is judged on its own (`C-Inline`).
  > A call with a runtime argument that is not folded is emitted, specialized on its comptime parameters (`C-Specialize`).
- **[C-Valid] Comptime Boundary:**  
  $$
  \frac{\text{Comptime} \in \text{Flags}(e) \quad \alpha(\text{Call}(e)) : \text{Block} \quad a \in \text{FunctionInputs}(e) \quad \text{Comptime} \notin \text{Flags}(a)}{\text{ill-formed}}
  $$
  > **In Plain English:** You cannot feed a runtime variable into a compile-time computation the interpreter runs.
  > A host hook (`H-Hook`) or a level-0 builtin is different: it is handed each argument as a binding, not as a value, so it may take a runtime binding and read its identity — its entity, type, register, or attributes.
  > That is what `std.meta.entity_of`, `std.attributes.*`, `compiler.assembler.share_register`, `std.diagnostics.assert` and `compiler.assembler.register_for` do.
  > A hook that needs the *value* of a runtime argument is ill-formed.
- **[C-Order] Lexical Effect Ordering:**  
  $$
  \text{Within a level, store mutations take effect in lexical declaration order.}
  $$
  > **In Plain English:** Compile-time side effects (like adding an attribute or modifying a type) execute in strict order from top to bottom of the file.
- **[C-Type] Comptime Propagation from Type:**  
  $$
  \frac{e : \text{TypeOf} \quad t = \alpha(\text{TypeOf}(e)) \quad \text{AlwaysComptime} \in \text{Flags}(t)}{\text{Flags}(e) := \text{Flags}(e) \cup \{\text{Comptime}\}}
  $$
  > **In Plain English:** Any variable whose type carries `AlwaysComptime` is automatically marked as `Comptime`.
  > The builtins `type`, `block`, `deduced type`, `pack`, `compiler.entity` and `compiler.level` carry it, as does any type passed to `std.types.always_comptime`.
  > Every type is a value of type `type`, so every type is comptime.
- **[C-FnType] A Function Is Comptime:**  
  $$
  \frac{e : \text{TypeOf} \quad \alpha(\text{TypeOf}(e)) \text{ is a function type}}{\text{Flags}(e) := \text{Flags}(e) \cup \{\text{Comptime}\}}
  $$
  > **In Plain English:** Only functions have function types (`TF-FnType`), and the compiler always knows which code a function declaration names, so every function is comptime.
  > A function's comptime-ness says nothing about its calls: whether a call folds is `C-Call`'s question, answered by the arguments and by the function type's flags.
  > A function held at runtime is a function pointer, which is an ordinary runtime value (`FP-Type`).
- **[C-RuntimeParam] Parameters of Value Types Are Runtime:**  
  $$
  \frac{p \text{ a parameter of } f \quad t = \alpha(\text{TypeOf}(p)) \quad \text{AlwaysComptime} \notin \text{Flags}(t) \quad t \text{ is not a function type}}{p \text{ is a runtime parameter: in every emitted body of } f\text{, } \text{Comptime} \notin \text{Flags}(p)}
  $$
  > **In Plain English:** Whether a parameter is comptime is a property of its type, not of what a caller passes.
  > A parameter of an always-comptime type (`type`, `block`, `deduced type`, `pack`, or any type marked `std.types.always_comptime`) or of a function type is comptime: every argument to it is comptime (`C-Type`, `C-FnType`), and each emitted body is specialized on its value (`C-Specialize`).
  > Every other parameter is runtime: an emitted body of `f` is one body for every value it receives, so nothing in the body can fold on it, and a `std.if` on it keeps both branches.
  > A comptime argument to a runtime parameter of an emitted call is therefore a runtime operand and must be converted to runtime first (`WF-ToRuntime`); a call that folds runs in the interpreter and passes it as is (`C-Interpret`), and an inlined call splices the body with the parameter as another name for the argument, stage unchanged (`C-Inline`).
  > A function that needs a value at compile time — a lane count, a flag that picks an algorithm — says so in the parameter's type: a `distinct_copy` of the value type marked `std.types.always_comptime`, whose every value is comptime and which no caller can pass at runtime.
  > The type of `p` is read after deduction, so a deduced parameter `v: T` is comptime exactly when the argument's type is always-comptime or a function type.
- **[D-Deduce] Bidirectional Deduction:**  
  $$
  \frac{f : (T_r : \text{deduced type}, T : \text{deduced type}, v : T) \to T_r \quad \text{TypeOf}(x) = \tau \quad \text{expected}(c) = \rho}{\langle c : \rho = f(x) \rangle \rightsquigarrow f(\rho, \tau, x)}
  $$
  > **In Plain English:** When a function uses `deduced type`, the compiler solves the missing types from both directions: looking forward from the argument types passed in ($\tau$), and looking backward from the return type expected by the left-hand side assignment ($\rho$).
  > Deduced parameters are never written at the call site.
  > A deduced type neither direction solves — typically a `_` destination receiving a `_` return — is ill-formed, so such a destination names its type (`_ : void = std.if(...)`).
- **[D-Return] A `_` Return Is a Deduced Parameter:**  
  $$
  (p_1, \dots, p_n) \to \_ \;\equiv\; (T_{\text{ret}} : \text{deduced type}, p_1, \dots, p_n) \to T_{\text{ret}}
  $$
  > **In Plain English:** `(...) -> _` does not mean "returns nothing"; it means the return type is solved at each call site from the type the destination declares (`D-Deduce`), exactly as if the function had a leading deduced parameter.
  > A body cannot name that hidden parameter, so a function whose body must name its own return type declares `Tret: deduced type` explicitly instead.
  > A body that returns a value of another type is ill-formed in that specialization (`S-Assign`).
- **[D-Assert] A Leading Assertion Solves a Constructed Parameter Type:**  
  $$
  \frac{T \text{ deduced, unsolved by D-Deduce} \quad \text{the body opens with } \mathrm{std.diagnostics.assert}(\mathrm{std.types.is\_same\_type}(P, g(\dots T \dots)), m) \quad P \text{ solved} \quad P = g(\dots \tau \dots) \text{ (M-Ctor)}}{T := \tau}
  $$
  > **In Plain English:** A parameter line cannot write `std.types.pointer(T)` (`TF-Name`), so a function taking a pointer to its deduced `T` takes a deduced `Tptr` and opens its body by asserting `std.types.is_same_type(Tptr, std.types.pointer(T))`.
  > Deduction reads those opening assertions: once `Tptr` is solved, the assertion runs as a match rather than a test, and if `Tptr` was built by the same type constructor (`std.types.pointer`, `std.types.array`, `std.types.function_pointer`, or `std.types.vector`), `T` is solved from what it was built from (its `PointerInformation` component), recursively for a constructor applied to a constructor, to the depth `IL-Deduce` sets.
  > A `Tptr` the constructor did not build, a `distinct_copy` of one included (`M-Distinct`), solves nothing, and `T` is left to `D-Deduce`'s error; once every parameter is solved the assertion is an ordinary one (`DG-Assert`).
  > The opening is the body's leading run of such assertions and the bindings they name (the constructed type, the condition, the message); deduction reads nothing after it, so a caller's deduction depends on the callee's signature and those lines alone.
- **[C-Splice] Comptime Block Selection:**  
  $$
  \frac{\mathrm{std.if}(c, t, f) : \text{Call} \quad \text{Comptime} \in \text{Flags}(c)}{\text{only the block whose condition holds is spliced; the other is parsed but never resolved, typed, or evaluated}}
  $$
  > **In Plain English:** When the condition of an `std.if` is known at compile time, only the taken branch survives into the program.
  > The other branch contributes no instructions, no names, and no errors, so it may use an optional name the machine lacks (`T-Optional`).
  > A comptime recursion over a comptime index therefore unrolls a whole computation into straight-line code.
- **[C-Compiles] Speculative Validity Probes (`compiler.compiles`, `std.compiles`):**  
  $$
  \frac{b : \text{block} \quad \mathrm{compiles}(b) : \text{Call}}{\text{Comptime} \in \text{Flags}(\mathrm{compiles}(b)) \quad \mathrm{compiles}(b) = \begin{cases} 1 & b \text{ resolves, types, and comptime-folds with zero errors under the current bindings} \\ 0 & \text{otherwise} \end{cases}}
  $$
  > **In Plain English:** `std.compiles(probe)` (and Level-0 `compiler.compiles(probe)`) checks whether `probe` compiles cleanly under the active scope and specialization bindings, returning a compile-time `std.u1` (`compiler.bit`) equal to `1` if valid and `0` otherwise.
  > Like an untaken `C-Splice` branch, `probe` is parsed but never evaluated as part of its enclosing block; it runs exclusively inside a sandbox that rolls back every diagnostic, created entity, effect-log write (`FlagsLog`, `AlignmentLog`, `OnLog`, `OverloadsLog`, `AttributesLog`), type-former cache entry, layout cache entry, and comptime memory allocation before returning.
  > Inside a generic or parameterized function, `std.compiles(probe)` evaluates per concrete specialization (`C-Specialize`) so `std.if(std.compiles(probe), ...)` can select type- or target-specific implementations (`T-Optional`, `N-Kind`) deterministically across all comptime hosts (`H-Det`).
- **[C-Inline] Inlining Splices the Body Before the Stage Is Decided:**  
  $$
  \frac{e : \text{Call} \quad c = \alpha(\text{Call}(e)) \quad \text{Inline} \in \text{Flags}(\text{TypeOf}(c)) \cup \text{Flags}(e) \;\lor\; e \text{ passes a block (B-Inline)}}{\text{the body of } c \text{ is spliced into the caller's block as a fresh scope, and the stage of the splice is the caller's}}
  $$
  > **In Plain English:** An inlined function has no call site of its own: its body is written into the caller as a block, so `B-Scope` applies to it — the names it declares are local to the splice and invisible to the caller, and the value it yields is the value of the call (`C-Term`).
  > Inlining is decided before folding: an inlined call is never folded as a whole, and each call in the splice is judged on its own.
  > A `std.return(v)` of the inlined function transfers control directly to the exit of the splice (yielding $v$ as the value of the splice), terminating any enclosing `std.if` or loop blocks within the splice without exiting the caller (`B-Return` applies to the caller's own returns only).
  > Each splice gets its own scope, so the same helper can be spliced twenty times in one block without the names colliding.
  > What does cross the boundary is the stage: `std.is_comptime_evaluation()` inside the splice reports the *caller's* stage, which is what makes `std.comptime_to_runtime_if_needed` possible.
  > A call is inlined when its function type carries `Inline`, when it is written `inline f(...)`, or when it passes a block.
- **[C-Term] What a Terminator Hands Back:**  
  $$
  \frac{t = \mathrm{std.return}(v) \text{ or } \mathrm{std.block\_result}(v) \text{ ending body or block } B}{t \text{ is emitted} \iff B \text{ is the body of an emitted function, or a block spliced by a control-flow call whose choice is made at runtime}}
  $$
  > **In Plain English:** A terminator is not folded or emitted by `C-Call`; it follows what it ends.
  > Where the value has to meet other values at runtime — the return of an emitted function, the yield of an `std.if` branch whose condition is runtime — the terminator is emitted, so its value must be runtime (`WF-ToRuntime`).
  > Everywhere else — a folded body, an inlined function, a block used as a value, a branch `C-Splice` chose — the terminator hands back the binding itself, stage unchanged, and the receiving declaration becomes another name for it (`A-Bind`).
  > That is why `std.types.size_bits(T)` can be used in emitted code without converting to runtime: the splice hands back the comptime result as is.
- **[C-Specialize] Specialization by Comptime Parameters:**  
  $$
  \frac{e \text{ an emitted call to } f \quad f \text{ has a body} \quad K = \langle (i, v_i) \mid a_i \in \text{FunctionInputs}(e),\ p_i \text{ the parameter it binds is not a runtime parameter (C-RuntimeParam)},\ v_i = \text{value of } a_i \rangle}{e \text{ calls } f_K \text{, one specialization per distinct } K \text{, in which each such } p_i \text{ is bound to } v_i \text{ and is comptime, and every other parameter is runtime}}
  $$
  > **In Plain English:** A call that cannot fold because some argument is runtime gets its own copy of the callee for its comptime parameters: types, deduced types, blocks, packs (`F-Specialize`), functions, and values of types marked `std.types.always_comptime`.
  > In that copy those parameters are comptime bindings, so every call in the body whose inputs are all comptime folds (`C-Call`), a `std.if` on one of them keeps one branch (`C-Splice`), and only what depends on the runtime parameters is emitted.
  > Values are compared by their bytes, types and other entities by identity.
  > Every other parameter is runtime (`C-RuntimeParam`), so `scale(x, 3)` with runtime `x` emits one body of `scale` shared by every factor, and the `3` must be converted to runtime first (`WF-ToRuntime`); a `scale` that wants its factor built in takes it as an always-comptime type.
  > The key is part of the call, not of the function: the same `f` may fold at one call and be specialized at another (`C-Stage` tells the body which).
  > Specializations are memoized like formers (`TF-Memo`) and belong to the level that creates them (`L-Tower`).
  > Nothing is specialized for a bodyless prototype or an indirect call (`FP-Call`); their comptime operands are converted to runtime instead (`WF-ToRuntime`).
- **[C-ToRuntime] Bridging a Comptime Value to Runtime:**  
  $$
  \mathrm{std.comptime\_to\_runtime}(v) \rightsquigarrow v' \quad \text{Flags}(v') := \text{Flags}(v) \setminus \{\text{Comptime}\}
  $$
  > **In Plain English:** The primitive emits a load of the constant, so the binding it lands in is an ordinary runtime value that no later comptime computation can see.
  > It is the only way across the boundary: nothing is converted implicitly.
  > The argument must be comptime — handing the primitive a value that is already runtime is ill-formed, since there is nothing to convert — and its type must not be always-comptime, since such values have no runtime form.
- **[C-Stage] Querying the Current Evaluation Stage:**  
  $$
  \text{Comptime} \in \text{Flags}(\mathrm{std.is\_comptime\_evaluation}()) \quad \text{always}
  $$
  $$
  \mathrm{std.is\_comptime\_evaluation}() = \begin{cases} 1 & \text{the enclosing evaluation is folding this code} \\ 0 & \text{the enclosing evaluation is emitting it} \end{cases}
  $$
  > **In Plain English:** A function that is sometimes folded and sometimes emitted (one called with all-comptime arguments in one place and a runtime one in another, `C-Call`, `C-Specialize`) can ask which it is and branch on the answer.
  > The answer is itself always known at compile time, so it can drive an `std.if`, and `C-Splice` keeps only the branch that applies.
  > There is no implicit bridging between the two worlds: the program states the transition with `std.comptime_to_runtime` where it needs one.
- **[C-Interpret] Interpretation Executes Every Call:**  
  $$
  \frac{\text{a call } e \text{ is folded} \quad e' \text{ is a call in the body of } \alpha(\text{Call}(e))}{e' \text{ is executed by the comptime interpreter, whatever the flags of its callee's type}}
  $$
  > **In Plain English:** `NeverComptime` is a statement about call sites the compiler would otherwise emit: such a call is never folded *there*.
  > Inside a body the interpreter is already running, there is nothing to emit, so every call is executed — including memory primitives (`MEM-Comptime`), indirect calls through a comptime function address (`FP-Call`), and `std.comptime_to_runtime`, which is the identity there, since there is no runtime to cross to.
  > Behavior that would be undefined at runtime (`UB`) is a compile error when the interpreter meets it.
  > This is what lets a comptime metaprogram use the same containers the program uses at runtime.
  > A prototype the machine supplies (`I-Extern`) is never run by interpreting the body bound to it, which may be machine code or a software body from `standard.emulated.doir`, and differs per target: the host runs it with the semantics this specification gives it (§14, §13, `N-Convert`, `N-FloatConvert`, `N-Overflow`, `std.reinterpret_bits`, `std.copy`), at the target's widths (`H-Target`), so the answer depends on neither host nor machine (`H-Det`).
- **[Q-Cycle] Cycles Are Errors:**  
  $$
  \frac{\text{answering question } q \text{ requires the answer to } q}{\text{ill-formed, reported with the chain of questions that closes the cycle}}
  $$
  > **In Plain English:** Every question the compiler answers — what a name or alias resolves to, a type's layout, a deduced type, the value of a comptime call, or a library-defined query (`Q-Library`) — may need the answers to others, and one that needs its own answer is an error naming the loop: an alias chain back to itself, a struct that contains itself by value, a comptime call whose argument is its own result.
  > `QueryDemand` finds the loop on its stack of running queries, and `WaterfallDemand` on its stack of active evaluations; both report the same chain.
  > A comptime evaluation that never terminates does not compile: it stops at the step limit (`IL-Steps`) with a diagnostic.
- **[Q-Library] Library-Defined Memoized Queries (`compiler.levels.bind_query`):**  
  $$
  \frac{\mathrm{compiler.levels.bind\_query}(f, \nu) \quad \text{pure } f(\kappa) \to V}{\text{calling } f(\kappa) \text{ under QueryDemand memoizes on } \langle f, \kappa, \tau \rangle\text{, tracks all ECRS reads, fires early cutoff on equal } V\text{, and owns every attribute } f \text{ writes}}
  $$
  > **In Plain English:** Libraries do not merely scan existing ECRS components (`AT-Query`) or run mutating passes (`L-Bind`) — they can add **their own incremental queries** to the compiler's query engine.
  > A library binds a pure analysis function (such as dominators, alias analysis, escape analysis, liveness, or taint tracking) with `compiler.levels.bind_query(f, name)` at level scope.
  > Under `QueryDemand` (`P-Full`), every ECRS read `f` makes through `compiler.attributes` is automatically recorded in the query's `Reads`; if `f` writes derived analysis attributes to entities, those components belong to `f`'s `Outputs` and are cleanly evicted on invalidation; if an edit leaves `f`'s inputs unchanged (or `f` recomputes an equal result), early cutoff prevents downstream passes from re-running.
  > Under `WaterfallDemand` (`P-Core`), `f` executes directly on demand with cycle detection (`Q-Cycle`).
  > Mutating IR declarations (calls, blocks, types) inside a bound query is forbidden (`M-Freeze`); only pure return values and query-owned analysis attributes are permitted.

---

## 11. The Comptime Host

- **[H-Hook] Host Hooks:**  
  $$
  \frac{f \text{ a bodyless prototype} \quad \text{Rank}(f) \ge 1 \quad \text{AlwaysComptime} \in \text{Flags}(\alpha(\text{TypeOf}(f)))}{f \text{ is supplied by the comptime host, at every level, for every target}}
  $$
  > **In Plain English:** A prototype whose type is marked `std.types.always_comptime` only ever runs inside the compiler, so the compiler's host supplies it (`reference/host.doir`): `std.import`, `std.diagnostics.*`, `std.packs.*`, `std.functions.address` and `bind_arguments`, `std.static.*`, comptime memory/numeric/vector/atomic primitives, and aliases to the Level-0 `compiler.attributes` and `compiler.builder` floor.
  > Reflection helpers in `std.meta.*` that read ECRS components (`type_of`, `name_of`, `size_bits`, `field_count`, `is_call`, …) are **not** bespoke host hooks — they are thin DOIR wrappers over `compiler.attributes` (`AT-Core`, `AT-Query`, `RF-Wrapper`).
  > Every other prototype is supplied by a lower level or the linker (`I-Extern`).
  > A hook is one entry in the `HostServices` table (`H-Services`), which Mizu reaches through a host-call opcode and the native JIT through a direct indirect call.
- **[H-Services] The HostServices Table:**  
  $$
  \text{HostServices} = \langle h_1, \dots, h_n \rangle \quad \text{one C-ABI function pointer per host hook listed in } \texttt{reference/host.doir}\text{, looked up by name (H-ABI)}
  $$
  > **In Plain English:** Jitted comptime code reaches the compiler through one table of C-callable function pointers, one entry per host hook.
  > An argument of an always-comptime type crosses as a `compiler.entity` naming the binding; any other argument crosses as its value in the host's C representation of the target layout (`H-Target`).
  > Memory allocation for comptime memory (`MEM-Comptime`) and the comptime bodies of machine primitives (`C-Interpret`) are reached the same way.
  > The hooks the table must provide are listed in `reference/host.doir`.
- **[H-ABI] The HostServices Table Is Versioned and Handle-Disciplined:**  
  $$
  \text{HostServices} = \langle \text{version}, \langle h_1, \dots, h_n \rangle \rangle, \quad \text{a hook is addressed by name and version, not by position}
  $$
  > **In Plain English:** A host has to say which revision of `reference/host.doir` it implements, and a hook is looked up by name rather than by its slot in the array, so adding a hook does not break a host written against an older one.
  > Entity handles cross the boundary only as `compiler.entity` values (`MEM-Escape`).
  > An id held by a host is not safe: a renumbering (`E-Remap`) runs between levels and rewrites every id the store knows, so a host that must remember something across one holds a handle the store issued, not an id it read.
- **[H-Boot] Bootstrap Names versus Hook Names:**  
  $$
  \frac{n \text{ is a name a comptime program needs}}{n \text{ is a host hook (H-Hook)} \quad \text{unless } n \text{ is required before level } 1 \text{ can run, or by code that cannot name } \mathtt{std}}
  $$
  > **In Plain English:** Two sets of names answer the same question — what may metaprogramming call? — from opposite ends.
  > `compiler` is the **bootstrap**: its functions are implemented by the compiler itself, interpreted or jitted in the compiler's own process, before any target code exists.
  > Host hooks are the **boundary**: they are not code, and a mizu backend or a JIT supplies them (`H-Hook`).
  > Hooks over entities live in `std.meta`; hooks over source values (`std.import`, `std.attributes.*`) live beside the `std` names they serve.
  > Neither is interpreted, and `H-Det` guarantees both give the same answer.
  >
  > `compiler` holds two kinds of name, and nothing else.
  > The **bootstrap** is what gets a first implementation off the ground before Level 1 can run: primitive type formers and minimal encoding helpers.
  > The **floor** is what code that cannot name `std` needs (Level-1 architectures, ABIs, OSes, formats, and builds that do not import `std` at all):
  > - **Direct ECRS access (`compiler.attributes.*`):** attribute IDs, point reads/writes, and zero-allocation flat-slice queries (`AT-Query`, `AT-Core`) — allowing Level-1 formats (`format.elf_dwarf.doir`), custom allocators, optimizers, `doir lsp`, and `std`-free towers to query and author pinned schemas `1..37` (`Location`, `Flags`, `PhysicalRegister`, `FrameLayout`, `StackOffset`, `CodeSpan`, `LinkerMetadata`, `ExceptionPersonality`, `libparse` CST/diagnostics, and canonical aliasing/TBAA/provenance/GC/unwind/ABI/mangler metadata) without violating `L-Mono`.
  > - **The canonical Builder Interface (`compiler.builder.*`):** programmatic IR construction, mutation, block cloning, incremental O(1) def-use queries (`use_count`/`use_at`), Level-0 diagnostics (`report_diagnostic`), poison error typing (`compiler.error_type`), and structural verification (`verify`) (`IR-Build`, `IR-Invariants`, `IR-Clone`, `S-Error`) — allowing Level-1 passes, `I-Language` frontends, C embedders, and `std`-free builds to construct, analyze, verify, and rewrite DOIR directly in ECRS.
  > - **Tower, pass, query & frontend binding (`compiler.levels.*`):** `make`, `this_file`, `lower_to`, `check`, `bind_pass`, `bind_query`, `bind_frontend`, `bind_peg_frontend`, `bind_frontend_extension`, `set_host`, `bundle`, `jit_backend`.
  > - **Output, FFI & build floor:** `compiler.sections.*`, `compiler.symbols.*`, `compiler.relocations.*`, `compiler.artifacts.*`, `compiler.build.*`, `compiler.load_library`/`load_from_library`/`set_symbol_name`, `compiler.assembler.*`, `compiler.paste_file`, and `compiler.mark_terminator`.
  >
  > Every other name is either a minimal `HostServices` hook (`reference/host.doir`) or ordinary DOIR code in `std` (`RF-Wrapper`).
  >
  > A build without `std` keeps the entire core power of DOIR: ECRS queries (`compiler.attributes`), programmatic IR building (`compiler.builder`), custom levels/checks/passes/queries/frontends (`compiler.levels`), 4-layer targets, sections, and build scripts — losing only `std`'s portable library contract (`STD-Machine`, `I-Extern`, `T-Optional`, `std.os`).
  >
  > The test for a new name: *does Level-1 code (a backend/format) or a `std`-free build need it?*
  > If yes, it belongs in `compiler` (floor).
  > Otherwise, *can it be written in DOIR over `compiler.attributes` and `compiler.builder`?*
  > If yes, it belongs in a DOIR library (`std` or a user package) — **never** in host D code.
  > Only irreducible comptime-host operations (comptime memory, native FFI, imports, diagnostics) belong in `HostServices`.

  |     | `compiler` (Level-0 Floor) | `HostServices` (`reference/host.doir`) | DOIR Libraries (`std` & Packages) |
  | --- | --- | --- | --- |
  | How it runs | Implemented by the tiny core (direct native call / Mizu opcode) | C-ABI entry looked up by name + revision (`H-ABI`) | Ordinary DOIR code, JIT-compiled to native speed (`L-Bind`) |
  | Available from | Level 0: everywhere, including Level-1 backends/formats and `std`-free builds | Level declaring the prototype (`std` and above) | Any level importing the library |
  | Goal | Tiny, policy-free substrate | Minimal host bridge (~20 core families) | Everything else (`std.meta.*`, `defer`, loops, `optimize.pipelines.standard`, DWARF, GC, exceptions, coroutines, sanitizers) |
  | Examples | `compiler.attributes.*`, `compiler.builder.*`, `compiler.levels.*`, `compiler.sections.*`, `compiler.build.*`, `compiler.mark_terminator` | `import`, `diagnostics.*`, `static.*`, `stack.*`, `os.heap.*`, comptime numeric/vector/atomic ops | `std.attributes`, `std.meta.*`, `std.defer`, `std.for`, `std/optimize.doir`, `format.elf_dwarf`, `coroutines`, `garbage_collector`, `exceptions` |

  `compiler.entity` lives at Level 0 because `compiler.attributes`, `compiler.builder`, and `compiler_impl` hooks take entity handles below `std` (`L-Mono`); `std.meta.entity` aliases `compiler.entity`, `std.attributes` wraps `compiler.attributes`, and `std.meta.builder` wraps `compiler.builder`.
- **[H-Host] Comptime Host Selection:**  
  $$
  \frac{\text{cmp}(E) \text{ for target } \tau}{\text{executes in the compiler's process on its comptime host } h\text{, never on a target of the build}}
  $$
  > **In Plain English:** Compile-time metaprogramming and bound passes (`L-Bind`) run inside the compiler's process.
  > The core bakes in **Mizu** as its universal portable execution host (supporting every OS, ARM64, and `wasm32-wasi`, plus `libffi` closures for native `address_of` callbacks) and runs **plugin-free DOIR-source native JIT** directly through `format.jit.doir` + `os.comptime.doir` (selectable via `compiler.jit_backend(level)`) with zero hand-written native machine encoders.
  > The host belongs to the compiler, not to the tower: a build whose targets are x86 and SPIR-V still evaluates its comptime on the compiler's host, computing with $\tau$'s layouts (`H-Target`), and which host runs it never changes an answer (`H-Det`).
- **[H-Target] Target Layout on Host Machine:**  
  $$
  \text{Comptime blocks execute on host } h\text{, but evaluate layouts and byte order calculated against target } \tau.
  $$
  > **In Plain English:** Even if your compiler runs on a 64-bit x86 laptop, if you are compiling for a 32-bit ARM chip, compile-time evaluations will use the struct padding, alignment, pointer sizes and byte order of the 32-bit ARM target.
- **[H-Det] Host Determinism:**  
  $$
  \text{answer}(c, h_1) = \text{answer}(c, h_2) \quad \text{for any valid hosts } h_1, h_2
  $$
  > **In Plain English:** Compiling the exact same DOIR code on Linux, macOS, or `wasm32-wasi` will always produce the identical compile-time results.
  > The one exception is a call into a native library loaded with `std.load_library`, whose answers are the library's (`FP-Library`).
  > The same holds between hosts in one implementation: comptime run by a native JIT and by the Mizu VM gives the same answers, which is how the rule is tested.

---

## 12. Direct ECRS Attributes, Builder Interface, and Meta-Reflection

Every attribute and core compiler component lives in one `libECRS` store accessed through the Level-0 floor `compiler.attributes` (wrapped by `std.attributes` above Level 0) and constructed/rewritten through the canonical Level-0 `compiler.builder` (wrapped by `std.meta.builder`).

- **[AT-Type] Attributes Are Types:**  
  $$
  \frac{A : \text{TypeDefinition}}{\text{A} \text{ is an attribute id, and } C_A(v) \text{ is a component any entity may hold}}
  $$
  $$
  \mathrm{compiler.attributes.has}(e, \mathrm{id}(A)) \iff \mathrm{std.attributes.has}(v, A) \iff C_A(v) \text{ is defined}
  $$
  > **In Plain English:** Custom metadata is not a bag of string keys; it is a set of types.
  > Declaring a type registers the component named after it, and any entity in the database can then hold that component.
  > Asking whether a type "has the `aligned` attribute" means asking whether the `aligned` component is present on it.
  > Identity is the declaration: two types with identical bodies are two attributes.
- **[AT-Set] Attributes Hold Values of Their Own Type:**  
  $$
  \frac{\mathrm{std.attributes.set}(v, A, x) \quad \text{TypeOf}(x) \sim A \quad \text{Comptime} \in \text{Flags}(x)}{C_A(v) := \text{val}(x)}
  $$
  $$
  \mathrm{std.attributes.get}(v, A) \rightsquigarrow e \quad \text{TypeOf}(e) := A, \quad \text{val}(e) := C_A(v)
  $$
  $$
  \frac{\text{Block}(A) = \langle\rangle}{\mathrm{std.attributes.mark}(v, A) \rightsquigarrow C_A(v) := A()}
  $$
  > **In Plain English:** Once a type exists as an attribute, entities can be stamped with comptime values of that type, and reading the attribute back gives a binding of that type.
  > `mark` is the presence-only form, for an attribute type with no fields: it stores the one value of that type.
  > A hook attribute is a type whose field is a function pointer, so `get` returns something callable.
  > An attribute value outlives the level that set it, so it may not hold a pointer into comptime memory (`MEM-Escape`).
- **[AT-Id] Numeric Attribute Ids:**  
  $$
  \mathrm{compiler.attributes.id\_of\_type}(A) = \text{id}(A) \qquad \mathrm{compiler.attributes.set\_attribute\_id}(A, n) \rightsquigarrow \text{id}(A) := n
  $$
  > **In Plain English:** Every attribute type has a numeric id, the host's handle for its component.
  > `set_attribute_id` pins it to a known number so the core and libraries agree on reserved core components (`1..63`, starting with `std.meta.source_location.location = 1`); pinning an id another type already holds is ill-formed.
  > User-defined attribute types auto-allocate starting at `64`.
  > `id_of_name` returns the id of the attribute type with that fully qualified name; `std.attributes.id_of_type` and `id_of_name` wrap `compiler.attributes`.
- **[AT-Source] Source Locations:**  
  $$
  \mathrm{std.meta.source\_location.get}(e) = C_{\text{location}}(e) \quad (\text{pinned id } 1)
  $$
  > **In Plain English:** The parser or `compiler.builder.set_source_location` stamps declarations with a `location` attribute (file and byte range).
  > A source annotation at the end of a declaration (`<file:line:column>`, `<"file":l1-l2:c1-c2>`) replaces the parsed range with the one written, converting lines and columns to bytes in the named file; this is how generated DOIR and `I-Language` frontends point diagnostics and DWARF back at their source.
  > `start_line` and its siblings convert back.
- **[AT-Query] Direct Zero-Allocation ECS Store Queries:**  
  $$
  \mathrm{compiler.attributes.query}(S, A_1, \dots, A_k) = \langle\, e \in \mathrm{scope}(S) \mid \forall i \in \{1,\dots,k\}.\ C_{A_i}(e) \text{ is defined} \,\rangle
  $$
  > **In Plain English:** `compiler.attributes` (and `std.attributes` above Level 0) provides direct, zero-allocation flat-slice query access to `libECRS` (`query_count(scope, attribute_id)` and `query_at(scope, attribute_id, index)`, with multi-component intersections written in DOIR over them).
  > `scope` may be a block, function, level, or `compiler.invalid_entity` (the entire active store), honoring `C-Order`, `L-Freeze`, and `QueryDemand` read tracking (`Q-Library`).
  > Because it lives at Level 0, Level-1 formats (`format.elf_dwarf.doir`), backends, `std` passes, and user libraries all query ECRS directly with zero bespoke compiler indexing hooks.
- **[AT-Core] Pinned-ID Compiler Components & Pipeline Lifecycle:**  
  $$
  \forall K \in \mathcal{C}_{\text{core}},\ \text{id}(K) \in \{1,\dots,63\} \implies \mathrm{compiler.attributes}.\{\mathtt{has}, \mathtt{get}, \mathtt{query}\}(e, \text{id}(K)) \text{ accesses } K_{\tau}(e) \text{ for active target } \tau = \mathrm{compiler.attributes.active\_target}()
  $$
  > **In Plain English:** Core compiler components live directly in ECRS under reserved pinned IDs (`1..37`, `38..63` reserved; declared at Level 0 in `compiler.attributes.core`, aliased as `std.meta.core`, with field layouts in `reference/compiler.doir` and [`docs/minimal-core-spec.md`](docs/minimal-core-spec.md)), automatically selecting the active target $\tau$ for target-keyed components (`T-Split`).
  > Because the component struct types live at Level 0 alongside `compiler.field_of` (which projects a field directly out of a comptime aggregate without storing `AlwaysComptime` handles in memory, preserving `MEM-Escape`), Level-1 formats, pluggable allocators, optimizers, `I-Language` frontends, and `std`-free builds share one canonical schema without violating `L-Mono`.
  > Each component has a well-defined pipeline stage and mutability:

  | Pinned Component(s) | Available From | Mutability | Target-Keyed |
  | --- | --- | --- | --- |
  | `Location` (1), `Name` (3), `Parent` (5), `Block` (6), `Flags` (2) | Parse / `compiler.builder` | Read (`Location`/`Flags` via builder/modifiers) | No |
  | `SymbolName` (4), `BlockPasses` (18), `LinkerMetadata` (19), `ExceptionPersonality` (20), `AbiOverride` (36), `ManglerOverride` (37) | Ascent (before level freeze) | Read/Write (`M-Freeze` enforced); `18..20`, `36..37` inherit lexically (`AT-Inherit`) | No |
  | `TypeOf` (7), `TypeDefinition` (8), `PointerInformation` (9), `CallInformation` (10), `FunctionSignature` (11), `ComptimeValue` (12), `FieldLayout` (21) | Semantic evaluation (on demand) | Read-only (mutations via `compiler.builder`) | `TypeOf`, `ComptimeValue`, `FieldLayout` yes |
  | `LoweredFrom` (13), `EffectEdge` (14) | Flat lowering | Read-only | Per lowered IR |
  | `ExtraSuccessor` (15) | Pre-`assign_registers` | Read/Write by lowering & `OPT-Block` passes | Per lowered IR |
  | `PhysicalRegister` (16), `FrameLayout` (22), `StackOffset` (23) | `assign_registers` / custom regalloc pass | Writable during regalloc (`REG-Phys`); read-only afterward | Yes ($\tau$) |
  | `CodeSpan` (17) | Post-`lower_functions` / `place_sections` | Read-only | Yes ($\tau$) |
  | `SyntaxNode` (24), `SyntaxChildren` (25), `SyntaxParent` (26), `SyntaxTokens` (27), `SyntaxDiagnostic` (28) | Parse / `libparse` `I-Language` frontends | Written by frontends (`I-Language`, aligned with `libparse`'s `parse.cst`); read by lowerers & `doir lsp` | No |
  | `AliasScope` (29), `NoAlias` (30), `TbaaType` (31), `PointerProvenance` (32), `GcRoot` (33), `GcSafepoint` (34), `UnwindLsda` (35) | Ascent / lowering / `OPT-Block` passes | Read/Write prior to freeze/emission; read by optimizers (`std/analysis.doir`, `std/aegraph.doir`) and Level-1 formats (`format.elf_dwarf.doir`) | `GcSafepoint`, `UnwindLsda` yes ($\tau$) once lowered |

  > Reading a post-register-allocation or post-placement component before that stage has run returns absent (`has == 0`), never stale memory.
  > Because these canonical schemas live at Level 0, independent frontends, shared analyzers/optimizers, custom register allocators, DWARF writers, precise GC stackmap writers, and zero-cost exception table writers compose through one ECRS vocabulary with zero bespoke core hooks.
- **[AT-Inherit] Lexical `Parent`-Chain Property Inheritance:**  
  $$
  \mathrm{effective}(e, A) = \begin{cases} C_A(e) & \text{if } C_A(e) \text{ is defined} \\ \mathrm{effective}(\mathrm{Parent}(e), A) & \text{if } A \text{ is inheritable and } \mathrm{Parent}(e) \text{ is defined} \\ \bot & \text{otherwise} \end{cases}
  $$
  > **In Plain English:** Direct queries (`compiler.attributes.has` / `get`, `std.attributes.has` / `get`) remain strictly local to `e`.
  > Scoped property queries (`compiler.attributes.has_effective` / `get_effective`, wrapped as `std.attributes.has_effective` / `get_effective` and `std.meta.attributes.*`) resolve inheritable attributes by walking `e`'s lexical `Parent` chain from innermost declaration to enclosing namespaces/blocks up to the enclosing file's root scope (reachable via `std.this_file() -> std.meta.entity`), so inner namespaces or functions override file-wide or outer-namespace settings without new syntax.
  > Core attributes `block_passes` (`18`), `linker_metadata` (`19`, merged field-by-field so e.g. a weak function inside a hidden namespace inherits `hidden` while explicit `strong` or `explicit_default` resets the inherited field), `exception_personality` (`20`), `abi` (`36`), and `mangler` (`37`) are inherently inheritable.
  > Any user-defined attribute type `T` opts into the same inheritance via `compiler.attributes.set_inheritable(T)` (`std.attributes.set_inheritable(T)`), subject to `M-Freeze`.
- **[IR-Build] Canonical Programmatic Builder Interface (`compiler.builder`):**  
  $$
  \text{The DOIR parser, } \mathrm{I\text{-}Language} \text{ frontends, C/host embedders, and DOIR passes all construct ECRS graphs through } \mathtt{compiler.builder}
  $$
  > **In Plain English:** DOIR is **builder-first**, not text-first: DOIR source syntax is merely one frontend calling `compiler.builder`.
  > Every one of the eight declaration forms in Part I §1 is directly constructible through `compiler.builder` (wrapped as `std.meta.builder` above Level 0):
  > - **Scopes & declarations:** `create_block`, `create_namespace`, `create_type`, `create_function_type`, `create_parameter`, `create_function`, `create_valueless`, `create_alias`.
  > - **Values & calls:** `create_integer_constant`, `create_float_constant`, `create_byte_constant`, `create_call`, `append_argument`.
  > - **Def-use, rewriting, diagnostics & verification:** `statement_at`, `argument_at`, `parameter_at`, `use_count`, `use_at` (backed by an incremental value def-use index covering call arguments and callees, making `use_count`/`use_at` O(1) and `replace_uses` O(uses)), `clone_block`, `replace_callee`, `replace_argument`, `replace_uses`, `move_statement`, `remove_statement`, `apply_flag`, `set_source_location`, `report_diagnostic`, and `verify`.
  >
  > An external language frontend (`I-Language`, `libparse`-backed DSL, ChocoPy) or C embedder (`libdoir_core`/`libdoir`) can construct entire modules, types, functions, and calls directly into ECRS without ever formatting or reparsing text, while pure-DOIR analysis and optimization passes rewrite IR at O(uses) cost without linear store scans.
- **[IR-Invariants] Builder Structural, Freeze, and Post-Pass Verification Guarantees:**  
  $$
  \forall \text{ builder call } \beta \text{ on target block } B:\quad \text{WF-Par}(B) \;\land\; \text{C-Order}(B) \;\land\; \text{E-Remap} \text{ hold immediately after } \beta;\quad B \text{ frozen (M-Freeze)} \implies \beta \text{ is ill-formed}
  $$
  > **In Plain English:** Every `compiler.builder` mutation preserves structural database invariants automatically:
  > 1. **Bijective parentage (`WF-Par`):** inserting, moving, or removing a declaration atomically keeps `Parent` and `Block` (or `FunctionInputs`) in sync, along with the incremental def-use index.
  > 2. **Lexical order keys (`C-Order`):** newly inserted declarations receive order keys strictly ordered between their neighbours without renumbering unrelated declarations.
  > 3. **Provenance (`AT-Source`, `LoweredFrom`):** created entities carry provenance pointing to the originating entity or explicit `set_source_location`.
  > 4. **Freeze discipline (`M-Freeze`):** attempting to mutate a frozen or lower-level entity, or mutating IR inside a pure `Q-Library` query or `L-Sema` check, is immediately rejected with a diagnostic.
  > 5. **Deferred semantic validation:** while a block is mid-construction, semantic rules (`WF-Val`, `WF-Term`, `SSA`, `S-Struct`) are checked on demand once construction finishes, allowing builders to emit statements in any natural order before closing a block with a terminator.
  > 6. **Unified post-pass & callable verifier (`doir.core.verify`, `T-Legal`):** a built-in structural + lowering legality verifier checks `WF-Par`, SSA def-before-use, typed calls, valid label targets, acyclic `EffectEdge`s, post-regalloc `PhysicalRegister`/`FrameLayout` completeness, zero dangling `EntityId`s, and `T-Legal` read-barriers. It runs automatically after every `I-Language` frontend, `bind_pass`, and level lowering under `--verify-passes` (and is always-on in debug and conformance test builds), and may be invoked directly by passes or frontends through `compiler.builder.verify(block)`.
- **[IR-Determinism] Stable Entity IDs Across Incremental Re-Runs:**  
  $$
  \text{Inside a QueryDemand pass or } \mathrm{I\text{-}Language} \text{ frontend } q:\quad \mathrm{id}(\text{created}_i) = \mathrm{stableId}(q, i)
  $$
  > **In Plain English:** When a `QueryDemand` pass, check, or `I-Language` frontend re-runs after an unrelated edit, `compiler.builder` hands back the exact same `EntityId` for the $i$-th entity it creates (and evicts entities no longer created), ensuring early cutoff fires cleanly and `E-Remap` stays deterministic.
- **[IR-Clone] Lexical Block Cloning (`compiler.builder.clone_block`):**  
  $$
  \mathrm{clone\_block}(B_{\text{src}}, B_{\text{dst}}, \text{before}) \rightsquigarrow B'_{\text{dst}} \text{ with fresh internal entities } \phi(e) \text{ for } e \in \text{subtree}(B_{\text{src}}) \text{ and external references preserved}
  $$
  > **In Plain English:** `clone_block` deep-clones a block (including nested blocks and attributes) into a destination scope, remapping every reference targeting an entity inside `B_src` to its newly created twin while keeping every reference to enclosing bindings intact.
  > This is the single core primitive powering pure-DOIR `lower_defers` (`B-Defer`), loop unrolling (`OPT-Block`), coroutine splitting, and macro expansion.
- **[RF-Entity] Reflection Retraction:**  
  $$
  \mathrm{std.meta.from\_entity}(\mathrm{std.meta.entity\_of}(v)) = v \qquad \mathrm{std.meta.entity\_of}(\mathrm{std.meta.from\_entity}(e)) = e
  $$
  > **In Plain English:** Converting a binding into a meta-handle (reflection) and back returns the exact same object without data loss.
  > `from_entity` hands back the entity itself, so its destination becomes an alias of it (`A-Bind`), with whatever stage the entity has.
- **[RF-Args] Call Site Introspection:**  
  $$
  \mathrm{std.meta.argument\_count}(c) = |\text{args}(c)| \qquad \mathrm{std.meta.argument}(c, i) = \text{args}(c)_i \qquad \mathrm{std.meta.call\_being\_inlined}() = \text{the call being inlined or folded}
  $$
  > **In Plain English:** A macro or compiler primitive can inspect how many arguments were passed to it (reading `CallInformation` via `compiler.attributes` + `compiler.builder.argument_at`) and get its own call from `call_being_inlined` (defined only inside a splice or folded evaluation).
- **[RF-Square] Reflection-Modifier Commutation:**  
  $$
  \mathrm{std.meta.types}.\mu(\mathrm{std.meta.entity\_of}(T)) = \mathrm{std.meta.entity\_of}(\mathrm{std.types}.\mu(T)) \quad \text{for every modifier } \mu \text{ in } \mathtt{std.types}
  $$
  > **In Plain English:** Mutating a type using a reflection handle has the exact same effect as mutating it directly in the source program.
- **[RF-Wrapper] Value Primitives Wrap Entity Primitives Over Direct ECRS:**  
  $$
  \mathrm{std.types}.\mu(T) = \mathrm{std.meta.from\_entity}(\mathrm{std.meta.types}.\mu(\mathrm{std.meta.entity\_of}(T))) \quad \text{for every } \mu \in \mathtt{std.types}
  $$
  $$
  \mathrm{std.functions}.\mu(f) = \mathrm{std.meta.from\_entity}(\mathrm{std.meta.functions}.\mu(\mathrm{std.meta.entity\_of}(f))) \quad \text{for every } \mu \in \mathtt{std.functions}
  $$
  > **In Plain English:** Every `std.types`, `std.functions`, `std.numbers`, and `std.attributes` reflection/modifier entry is an always-inline DOIR wrapper over its `std.meta` twin — and those `std.meta` entries themselves are thin DOIR wrappers over `compiler.attributes` (`AT-Core`, `AT-Query`) and `compiler.builder` (`IR-Build`), not bespoke host hooks.
  > Exceptions that take no type or produce runtime/specialized values directly (`integer_available`, `float_available`, `bfloat_available`, `self`, `field_pointer`, `functions.address`, `bind_arguments`, `load_library`, `pointers.null`, `create_overload_set`) stay direct wrappers or pure DOIR helpers over their respective primitives.
- **[RF-Fields] Field Enumeration:**  
  $$
  \frac{T : \text{TypeDefinition} \quad \text{Block}(T) = \langle f_1, \dots, f_n \rangle}{\mathrm{std.types.field\_count}(T) = n \quad \mathrm{std.types.field}(T, i) = \mathrm{std.meta.entity\_of}(f_i) \quad \mathrm{std.types.field\_type}(T, i) = \text{TypeOf}(f_i)}
  $$
  $$
  \frac{\mathrm{std.meta.entity\_of}(f) \in \{\mathrm{std.types.field}(T, i)\}_i}{\mathrm{std.types.field\_offset\_bits}(T, \mathrm{std.meta.entity\_of}(f)) = \text{offset}(f)}
  $$
  $$
  \mathrm{std.types.stride\_bits}(T) = \text{stride}(T) \qquad \frac{\text{Pointer}(T) = \langle t, n \rangle}{\mathrm{std.types.element_type}(T) = t} \qquad \mathrm{std.types.is\_union}(T) \iff \text{Union} \in \text{Flags}(T) \qquad \mathrm{std.types.is\_packed}(T) \iff \text{Packed} \in \text{Flags}(T)
  $$
  > **In Plain English:** A type's fields are readable as an ordered list, so metaprograms can walk a struct's layout.
  > Every declaration in an aggregate's body is a field.
  > A field is always named by its entity: `field(T, i)` gives the i-th, and `std.meta.entity_of(T.f)` gives a named one.
  > That entity is what `field_offset_bits` and `field_pointer` take.
  > `stride_bits` is the distance between consecutive elements, as `std.types.array` and `std.pointers.element_pointer` lay them out (`S-Field`); `element` is the element type of an array (and the pointee of a pointer, like `pointed_to_type`); `is_union` and `is_packed` expose the layout flags of `S-Field`, so a walk over the fields can tell overlapping members and absent padding apart.
- **[RF-FieldPtr] Field Pointers:**  
  $$
  \frac{o : \text{pointer to } T \quad f \in \text{Block}(T) \quad 8 \mid \text{offset}(f)}{\mathrm{std.types.field\_pointer}(o, \mathrm{std.meta.entity\_of}(f)) = o + \text{offset}(f) / 8 \text{ bytes, typed as a pointer to } \text{TypeOf}(f)} \qquad \frac{8 \nmid \text{offset}(f)}{\mathrm{std.types.field\_pointer}(o, \mathrm{std.meta.entity\_of}(f)) \text{ is ill-formed}}
  $$
  > **In Plain English:** There is no member-access syntax.
  > A field is reached by taking a pointer to the object and asking for a pointer to the field, then reading or writing it with `std.pointers.load` and `std.pointers.store`.
  > The field is named by its entity: `f : std.meta.entity = std.meta.entity_of(vec2.x)` (the path resolves by `R-Qual` descending into the type's block), or `std.types.field(vec2, 0)` when iterating.
  > The destination names the result type, `pointer(TypeOf(f))` (`D-Return`).
  > Memory is addressed in bytes, so a field of a packed aggregate that does not start on a byte boundary has no pointer; it is read and written through the object pointer with `std.pointers.load_field` and `store_field` (`MEM-Field`).

---

## 13. The `std` Abstract Machine, Arithmetic, SIMD Vectors, and Conversion *(Standard Library `std` Contract)*

- **[STD-Machine] Infinite-Register Mizu Is `std`'s Abstract Machine (and GPU Subset Mapping):**  
  $$
  \mathcal{M}_{\mathtt{std}} = \langle\, \text{unbounded SSA scalar \& 128-bit SIMD vector registers},\ \text{flat byte memory (stack, heap, static, TLS, volatile, C11 atomics)},\ \text{flat CFG + OS threads/channels} \,\rangle
  $$
  > **In Plain English:** Core DOIR itself has no intrinsic abstract machine or runtime semantics — a build without `std` defines whatever primitives its levels supply (`H-Boot`, `T-Device`).
  > To make portable libraries and programs meaningful, **`std` DOIR defines infinite-register Mizu as its formal portable abstract machine**:
  > - Unbounded SSA scalar values (`u1`, `u8`..`u64`, `i8`..`i64`, `f16`, `bf16`, `f32`, `f64`, with `f64` as Mizu's single scalar floating-point interchange format) and fixed-width SIMD vector values `std.types.vector(element_type, lane_count)` (`SIMD-Vector`).
  > - Flat byte-addressed memory supporting stack frames (`MEM-Stack`), heap (`MEM-Heap`), static storage (`MEM-Static`), thread-local storage (`MEM-TLS`), volatile accesses (`MEM-Volatile`), and lock-free C11 atomics (`MEM-Atomic`).
  > - Structured control flow (`std.if`, `std.while`, `std.for`, `std.defer`) lowering onto flat CFG labels, jumps, direct/indirect/tail calls, and `ExtraSuccessor` edges, plus threads and channels (`std.os.threads`, Mizu `parallel`).
  >
  > **GPU target mapping (SPIR-V/Vulkan, Metal, CUDA PTX, WebGPU WGSL):** GPUs map onto $\mathcal{M}_{\mathtt{std}}$ as a **checked structured subset + extension level** with zero GPU-specific concepts in the host D core (`T-Device`):
  > - **1-to-1 match:** SSA scalar values, `f16`/`bf16`/`f32`/`f64`, `vec2`/`vec3`/`vec4` (`std.types.vector`), FMA, atomics, and structured `std.if`/`std.while`/`std.for` (lowering directly to structured merge headers before CFG flattening).
  > - **Rejected at ascent (`L-Sema` `compiler.levels.check`):** recursion, function pointers / indirect calls, `std.os`/heap/dynamic libraries, raw cross-address-space pointer casts, and unstructured irreducible `jump_to`.
  > - **Added by GPU libraries & attributes:** address-space attributes (`storage`, `uniform`, `workgroup`, `private`), thread/workgroup builtins & barrier intrinsics, and host-to-device grid dispatch through `T-Bridge` (`compiler_impl.bridges.spirv.call` + `compiler_impl.export_entry`).
- **[N-Operand] Operand Types:**  
  $$
  \text{arithmetic, bitwise and } \mathtt{max}/\mathtt{min} \text{ take base types}; \quad \text{comparisons also take pointers}; \quad \text{logical operations take } \mathtt{std.u1}
  $$
  > **In Plain English:** `add`, `subtract`, `multiply`, `divide`, `remainder`, `negate`, `max` and `min` work on integer and `Float` types; the bitwise operations and shifts on integer types only; `square_root`, `is_not_a_number` and `is_infinite` on `Float` types only.
  > The six comparisons work on base types and on pointers, comparing pointer addresses as unsigned integers.
  > Nothing applies to aggregates: compare them field by field.
- **[N-Kind] One Prototype per Kind:**  
  $$
  \mathtt{std}.\omega(a, \dots) = \begin{cases} \mathtt{std.float}.\omega(a, \dots) & \text{Float} \in \text{Flags}(T) \\ \mathtt{std.integer}.\omega(a, \dots) & \text{otherwise} \end{cases} \qquad \omega \in \{\mathtt{add}, \mathtt{subtract}, \mathtt{multiply}, \mathtt{divide}, \mathtt{remainder}, \mathtt{negate}, \mathtt{max}, \mathtt{min}, \mathtt{is\_negative}, \mathtt{is\_positive}\} \cup \text{the six comparisons}
  $$
  > **In Plain English:** The operations that take both integers and floats are inline wrappers in `std`, each handing its operands to the prototype of the same name in `std.integer` or `std.float`, by the kind of their type.
  > Callers name only the wrapper; the split is for backends, because a prototype binds per operation, not per type (`I-Extern`).
  > A machine with integer instructions and no float unit defines `std.integer.add` and leaves `std.float` to the software bodies of `standard.emulated.doir`, so every float operation still works there.
  > `std.integer` takes pointers too, for the comparisons (`N-Operand`), and each family has the semantics this section gives the operation on its kind.
- **[N-Wrap] Integer Arithmetic Wraps:**  
  $$
  \omega(a, b) = \text{exact}(\omega(a, b)) \bmod 2^{n} \quad \text{for } \omega \in \{\mathtt{add}, \mathtt{subtract}, \mathtt{multiply}, \mathtt{negate}, \mathtt{shift\_left}\}
  $$
  > **In Plain English:** Unchecked integer arithmetic keeps the low $n$ bits of the exact result, read as two's complement for a `Signed` type; `std.would_overflow` asks beforehand whether that loses anything (`N-Overflow`).
  > `divide` truncates toward zero and `remainder` takes the dividend's sign; the most negative value divided by −1 is the most negative value, with remainder 0.
  > `shift_right` is arithmetic on a `Signed` type and logical otherwise.
  > `is_negative` and `is_positive` compare with zero, so `is_negative` is always 0 on an unsigned type.
- **[N-Undefined] Undefined Integer Operations:**  
  $$
  \text{divide or remainder by } 0, \text{ and a shift by a negative amount or by at least the width, are undefined (UB)}
  $$
  > **In Plain English:** These have no result, so they are undefined at runtime and a compile error when folded.
- **[N-Float] Floating Point:**  
  $$
  \text{operations on a Float type follow IEEE 754 binary arithmetic, rounding to nearest, ties to even}
  $$
  > **In Plain English:** Division by zero gives an infinity and invalid operations give NaN, as IEEE 754 says; nothing on a `Float` type is undefined.
  > Every comparison with a NaN is 0 except `is_not_equal`, which is 1.
  > `remainder` is the remainder truncated toward zero (C's `fmod`).
  > `maximum` and `minimum` return NaN if either operand is NaN.
  > `std.integer` also supplies bit and wide-arithmetic primitives (`leading_zeros`, `trailing_zeros`, `count_ones`, `byte_swap`, `rotate_left`, `rotate_right`, `multiply_high`, `add_with_carry`, `subtract_with_borrow`), and `std.float` supplies rounding and sign primitives (`fused_multiply_add`, `abs`, `copysign`, `floor`, `ceil`, `trunc`, `round`), all emulated in `standard.emulated.doir` and overridable by hardware instructions (`I-Extern`).
  > In addition to `f32` and `f64`, optional 16-bit half-precision storage/conversion formats (`std.f16` IEEE 754 binary16 and `std.bf16` bfloat16) convert explicitly to and from `f32`/`f64` via `float_convert`, using hardware conversion instructions where available and `standard.emulated.doir` software conversions otherwise (`T-Optional`).
  > Targets may also optionally provide 80-bit IEEE extended precision (`std.f80`, x87 `long double`, queried via `std.numbers.float_available(80)` and `std.numbers.is_extended_float`), 128-bit integers (`std.u128`, `std.i128`, queried via `std.numbers.integer_available(128, signed)`), and ABI-tagged complex aggregates (`std.types.complex`, `std.types.is_complex`); backends omitting these remain fully conforming (`T-Optional`).
  > Constant folding and in-process comptime execution evaluate 128-bit integers and 80-bit extended floats deterministically in software (`H-Det`).
- **[N-Limits] Number Classification and Range:**  
  $$
  \mathrm{std.numbers.is\_integer}(T),\ \mathrm{std.numbers.is\_float}(T),\ \mathrm{std.numbers.is\_bfloat}(T),\ \mathrm{std.numbers.is\_extended\_float}(T),\ \mathrm{std.numbers.is\_signed}(T),\ \mathrm{std.numbers.is\_unsigned}(T) \in \{0,1\}
  $$
  $$
  \mathrm{std.numbers.min\_value}(T) = \min T \qquad \mathrm{std.numbers.max\_value}(T) = \max T \qquad \mathrm{std.numbers.not\_a\_number}(T) = \text{NaN} \qquad \mathrm{std.numbers.infinity}(T) = +\infty
  $$
  $$
  \mathrm{std.numbers.bits\_excluding\_sign}(T) = \begin{cases} \text{size\_bits}(T) & \text{unsigned} \\ \text{size\_bits}(T) - 1 & \text{signed} \end{cases} \qquad \mathrm{std.numbers.integer\_available}(b, s),\ \mathrm{float\_available}(b),\ \mathrm{bfloat\_available}(b) \in \{0,1\}
  $$
  > **In Plain English:** A checked-arithmetic library needs the range of a type, and a parameter line can only name a type, not constrain it.
  > These are the `std::numeric_limits` and `std::is_signed_v` equivalents: `min_value` and `max_value` return values of the queried type, and `bits_excluding_sign` counts value bits, excluding the sign bit of a signed type.
  > `is_integer` is true for every machine integer type including `std.u1`; code that must exclude the bool says so with an assertion (`DG-Assert`).
  > `is_float` is true exactly for the `Float` types; `min_value`, `max_value` and `bits_excluding_sign` are ill-formed on them, while `not_a_number` and `infinity` are defined on them.
  > The numeric types themselves live directly in `std.*` (`std.u8`, `std.i32`, `std.f64`, `std.pointer_sized`, etc.), while `std.numbers` holds numeric queries, limits, availability checks, and conversions, and `std.types` keeps the layout questions every type answers.
- **[N-Convert] Integer Extension and Truncation:**  
  $$
  \frac{\text{size}(T_{in}) \le \text{size}(T_{out})}{\mathrm{std.numbers.widen}(v) : T_{out} = \begin{cases} \text{sign-extend}(v) & \text{Signed} \in \text{Flags}(T_{in}) \\ \text{zero-extend}(v) & \text{otherwise} \end{cases}} \qquad \frac{\text{size}(T_{in}) \ge \text{size}(T_{out})}{\mathrm{std.numbers.truncate}(v) : T_{out} = v \bmod 2^{\text{size}(T_{out})}}
  $$
  > **In Plain English:** `std.reinterpret_bits` relabels the bits of a value as another type of the same size, and is ill-formed between types of different sizes.
  > Changing width is a real operation: `widen` widens by the source type's signedness, `truncate` keeps the low bits.
  > Both take their destination type from the binding they are assigned to (`D-Deduce`), accept equal widths (where they relabel signedness), and are ill-formed in the wrong direction or on a `Float` type.
  > `compiler.truncate_to_byte` is the bootstrap residue they replace.
- **[N-FloatConvert] Numeric Conversion Through Floats:**  
  $$
  \frac{\text{Float} \in \text{Flags}(T_{in}) \cup \text{Flags}(T_{out})}{\mathrm{std.numbers.float\_convert}(v) : T_{out} = \begin{cases} \text{round-to-nearest-even}(v) & T_{out} \text{ is Float} \\ \text{truncate toward zero}(v) & T_{out} \text{ is an integer} \end{cases}}
  $$
  > **In Plain English:** One primitive converts integer to float, float to integer, and between float widths; the destination type comes from the binding it is assigned to.
  > A float whose truncated value does not fit the integer type, or a NaN or infinity converted to an integer, is undefined (`UB`).
  > Between two integers use `widen` or `truncate`.
- **[N-Overflow] Overflow Tests:**  
  $$
  \mathrm{std.would\_overflow}.\omega(a, b) = 1 \iff \text{the mathematically exact result of } \omega(a, b) \notin [\mathrm{min\_value}(T), \mathrm{max\_value}(T)]
  $$
  > **In Plain English:** Every arithmetic primitive that can leave its type's range has a twin in `std.would_overflow` that answers only "would this overflow?": `add`, `subtract`, `multiply`, `divide` (a zero divisor, or the most negative value over −1), `remainder`, `negate`, `shift_left` (bits shifted out, or a shift at least the width), and `truncate` (the value does not fit the destination).
  > They read the operand type's signedness, fold like any call, and pair with the unchecked primitive (§13), which a backend fuses into one flag-setting instruction.
- **[SIMD-Vector] Fixed-Width SIMD Vector Types & Portable Operations:**  
  $$
  \frac{T \text{ scalar numeric } (\text{Integer} \lor \text{Float}) \quad n \in \{2, 3, 4, 8, 16, 32, 64\}}{\mathrm{std.types.vector}(T, n) \rightsquigarrow V \text{ with } \text{Flags}(V) \supseteq \{\text{Vector}\},\ \text{PointerInformation}(V) = \langle \text{vector}, T, n \rangle,\ \text{size}(V) = n \cdot \text{size}(T)}
  $$
  > **In Plain English:** `std.types.vector(element_type, lane_count)` builds a memoized (`TF-Memo`), fixed-width SIMD vector type structurally distinct from `std.types.array(element_type, lane_count)` and structs (`S-Struct`).
  > `std.types.is_vector(T)`, `std.types.element_count(T)`, and `std.types.element_type(T)` inspect vector types (`RF-Fields`), and `D-Assert` peels `std.types.vector(element_type, lane_count)` identically to `array`.
  > `std.vector.*` supplies 32 portable lane-wise operations (`splat`, `extract_lane`, `insert_lane`, `shuffle_bytes`, `lane_bitmask`, `bitwise_and`, `bitwise_or`, `bitwise_xor`, `select_bits`, `add`, `subtract`, `multiply`, `divide`, `fused_multiply_add`, `square_root`, `maximum`, `minimum`, `shift_left`, `shift_right`, `is_equal`, `is_not_equal`, `is_less`, `is_greater`, `is_less_equal`, `is_greater_equal`, `add_would_overflow`, `subtract_would_overflow`, `multiply_would_overflow`, `shift_left_would_overflow`, `convert_lanes`, `promote_lanes`, `pack_lanes`).
  > Every `std.vector.*` operation is total and deterministic — shift counts mask modulo lane width (while `shift_left_would_overflow` flags any non-zero lane at or above lane width, matching `N-Overflow`), lane indices mask modulo `lane_count`, and float-to-integer lane conversions saturate rather than invoking `UB` — folds identically at comptime (`H-Det`), and maps directly onto concrete Mizu's 32 × 128-bit vector bank (`Registers.v(0..31)`, `mizu.vector.*`, 50 stateful-width instructions: 31 integer/overflow + 19 floating-point).
- **[SIMD-Legalize] Vector Register Classes, Width Legalization & Scalar Fallback:**  
  $$
  \text{vector width } > W_{\text{hw}}(\tau) \implies \text{pure-DOIR legalization splits into } W_{\text{hw}}(\tau)\text{-bit chunks (L-Bind)}; \qquad W_{\text{hw}}(\tau) = 0 \implies \mathtt{standard.emulated.doir} \text{ scalar loop (I-Extern)}
  $$
  > **In Plain English:** Architectures with SIMD hardware declare vector register ranges via `compiler.assembler.vector_{caller_saved, callee_saved, argument, scratch}_registers` (`REG-Phys`) and override `std.vector.*` (`I-Extern`): `mizu.vector.*` on Mizu (`v0..v31`), SSE2/AVX2/FMA/F16C on x86-64, NEON on ARM64, and native `vec2`/`vec3`/`vec4` on GPU targets.
  > Vectors wider than the target's hardware register width (such as 256- or 512-bit vectors on 128-bit Mizu/SSE2/NEON) are split into legal hardware-width chunks by a pure-DOIR lowering pass (`L-Bind`), while architectures without SIMD hardware inherit lane-wise scalar implementations from `std/standard.emulated.doir` (`I-Extern`).

---

## 14. Memory: Stack, Heap, Atomics, TLS, and Static Storage *(Standard Library `std` Contract)*

- **[UB] Undefined Behavior:**  
  $$
  \text{A program whose run performs an operation this specification calls undefined has no meaning.}
  $$
  > **In Plain English:** The compiler need not diagnose undefined behavior and may assume it never happens; when it happens during comptime evaluation, it is a compile error (`C-Interpret`).
  > The undefined operations are listed where they arise; the memory ones are `MEM-Access`.
- **[MEM-Access] Loads, Stores, and Bulk Memory:**  
  $$
  \mathrm{std.pointers.load}(p, a{=}0) : T, \quad \mathrm{std.pointers.store}(p, v : T, a{=}0) \quad \text{require } \text{TypeOf}(p) \sim \mathrm{pointer}(T') \text{ with } T' \sim T
  $$
  > **In Plain English:** A load or store moves one whole value of the pointee type; to read a struct from a `byte_pointer`, reinterpret the pointer with `std.reinterpret_bits` first.
  > The optional comptime `alignment` parameter defaults to `0` (meaning the pointee's natural alignment); passing a power of two such as `1` performs an explicitly unaligned access (`load_volatile` and `store_volatile` accept the same optional `alignment` parameter).
  > Storing through a type carrying `ReadOnly` is a diagnostic.
  > Undefined (`UB`): accessing through a null, dangling, or misaligned pointer (relative to the effective alignment); reading memory never written; reading bytes as a type other than the one last stored there, except through an 8-bit type; writing a string literal's storage; and `offset` or `element_pointer` leaving the allocation the pointer points into (one past the end is allowed, but not accessed).
  > Bulk byte operations live in `std.memory.{copy, move, set, compare}` (software-emulated in `standard.emulated.doir` and overridable by targets, `I-Extern`), and optimizer/low-level hints live in `std.unreachable()`, `std.assume(cond)`, `std.expect(value, expected)`, and `std.prefetch(ptr, write, locality)`.
- **[MEM-Field] Field Loads and Stores:**  
  $$
  \frac{o : \text{pointer to } T \quad f \in \text{Block}(T) \quad \text{TypeOf}(f) \sim \tau}{\mathrm{std.pointers.load\_field}(o, \mathrm{std.meta.entity\_of}(f)) : \tau \text{ reads bits } [\text{offset}(f), \text{offset}(f) + \text{size}(\text{TypeOf}(f))) \text{ of } {*o}} \qquad \frac{\text{same premises} \quad v : \tau}{\mathrm{std.pointers.store\_field}(o, \mathrm{std.meta.entity\_of}(f), v) \text{ writes those bits and no others}}
  $$
  > **In Plain English:** These are the machine's hooks for fields that `std.types.field_pointer` cannot point at: a field of a packed aggregate that starts or ends inside a byte (`S-Field`, `RF-FieldPtr`).
  > They take the pointer to the whole object and the field's entity, which is comptime, so the offset and width are known when the call is lowered and the backend picks the access, typically a load of the bytes covering the field followed by a shift and mask, and for a store a read-modify-write of those bytes.
  > Every other bit of the object, including the other fields sharing those bytes, is left as it was.
  > They work on any field, byte-aligned or not, and like `load` and `store` the destination names the result type (`D-Return`).
  > `MEM-Access` applies to the object pointer: it must be non-null, live and aligned for `T`, and the bits read must have been written.
- **[MEM-Stack] Stack Memory Lives as Long as Its Frame:**  
  $$
  \mathrm{std.stack.allocate}(T, a{=}0) : \_ \quad \text{yielding a pointer to } T \text{ (D-Return)} \qquad \mathrm{std.stack.push}(n, a) : \mathtt{byte\_pointer},\ a \mid \text{address} \qquad \mathrm{std.stack.restore}(p) : \mathtt{void}
  $$
  > **In Plain English:** Stack memory belongs to the frame of the function it was allocated in and lives until that function returns, not until the enclosing block ends.
  > A splice (`C-Inline`, `B-Inline`) has no frame of its own, so an inlined allocation belongs to the caller, which is what lets a helper hand back stack memory.
  > `allocate` aligns to `max(align(T), a)` bytes (where `a` defaults to `0`, meaning natural alignment of `T`, and any non-zero `a` is a comptime power of two), yielding a pointer to `T` (`TF-Name` cannot write `pointer(T)` in a type position, so `D-Return` solves it from the destination binding's declared type); when a frame requires alignment above the ABI's default stack alignment, emission invokes the backend's optional `compiler_impl.prologue_aligned` and aligned frame-access hooks (`REG-Phys`, `T-Optional`).
  > `push(n, a)` reserves `n` bytes dynamically aligned to `a` (a power of two) while keeping the stack pointer ABI-aligned and anchoring the function's frame pointer, and `restore(p)` reclaims the dynamic stack block returned by `push` (along with any nested pushes above it).
  > `top` is the current top of the stack, and `std.stack.load` and `store` access a value at a byte offset from it.
  > An allocation inside a loop body allocates on every iteration, so cells a loop reuses are allocated before it.
- **[MEM-Heap] The Heap:**  
  $$
  \mathrm{std.os.heap.allocate}(n, a),\ \mathrm{std.os.heap.reallocate}(p, n, a) : \mathtt{byte\_pointer} \cup \{\text{null}\} \qquad \mathrm{std.os.heap.free}(p)
  $$
  > **In Plain English:** `allocate` returns `n` bytes aligned to `a`, or null when refused.
  > `reallocate` resizes `p`, keeping the first `min(old, n)` bytes, and returns null when refused, leaving `p` valid; a null `p` allocates.
  > `free` releases `p`; null is a no-op.
  > The heap is the operating system's, not the machine's: the operating system pasted into the target supplies the runtime bodies (`OS-Sig`, `I-Extern`), and the comptime host the comptime ones (`MEM-Comptime`).
  > Always-loaded `std.fat_pointers` builds counted, NUL-terminated fat pointers (`header { kind, count }` stored immediately before element 0, with pluggable `allocator_fn` defaulting to `std.os.heap`, plus `allocate`, `allocate_with`, `allocate_on_stack`, `resize`, `resize_with`, `free`, `free_with`, `size`, `kind`, `valid`) on top of `std.os.heap` and `std.stack`.
- **[MEM-Static] Static Storage:**  
  $$
  \mathrm{std.static.allocate}(T, a{=}0) \rightsquigarrow v \quad \text{Flags}(v) \supseteq \{\text{Comptime}\} \quad v \text{ points to zero-initialized storage for one } T \text{ aligned to } \max(\text{align}(T), a)
  $$
  $$
  \mathrm{std.static.allocate\_read\_only}(x) \rightsquigarrow v \qquad \mathrm{std.static.freeze\_read\_only}(s) \rightsquigarrow s \quad \text{(seals comptime-initialized slot } s \text{ read-only)}
  $$
  > **In Plain English:** Each `std.static.allocate` call owns one slot of static storage (with optional comptime alignment `a` defaulting to `0` for natural alignment), so a module can hold mutable state — a pluggable allocator, a counter, or an over-aligned global buffer.
  > `std.static.allocate_read_only` allocates an initialized read-only static slot in `object.read_only` (or `object.read_only_relocated` if it contains relocations): for an ordinary comptime scalar or aggregate value of type `T` it returns a static `pointer(T)`, and for a comptime string literal (`std.null_terminated_string`) it copies the UTF-8 bytes and zero terminator into `object.read_only` and returns a static `std.null_terminated_string` (`MEM-String`).
  > `std.static.freeze_read_only(slot)` seals a mutable static slot after comptime initialization so further stores are ill-formed; placement routes pure frozen data to `object.read_only` and relocated frozen data to the format's optional `object.read_only_relocated` role (e.g., ELF `.data.rel.ro` + `PT_GNU_RELRO`, falling back to `object.data` when a format omits that role, `O-Format`).
  > Comptime stores into static storage may write addresses of static slots (including interior byte offsets), external global prototypes (`I-Extern`), and function addresses (`FP-Address`), which emission records as data relocations (`O-Fixup`).
  > A slot belongs to the call entity and `T`: a splice or a specialization copies the call (`C-Inline`, `TF-Local`), so each copy has a slot of its own, while every folded run of one body with the same `T` shares one.
  > Its address is known before the program runs, like a function's (`FP-Address`), so the pointer is comptime and may be converted to runtime freely.
  > Stores to a writable slot during comptime write its initial contents; stores at runtime change it from there.
  > Exporting a root static allocation (`export g : ptr = std.static.allocate(...)`) emits it as a public global object symbol (`O-Visibility`).
- **[MEM-TLS] Thread-Local Storage:**  
  $$
  \mathrm{std.static.allocate\_thread\_local}(T, a{=}0) \rightsquigarrow v \quad \text{each OS/Mizu thread receives an independent zero-initialized (or comptime-initialized) instance of } T
  $$
  > **In Plain English:** `std.static.allocate_thread_local(T, a=0)` allocates a slot (aligned to `max(align(T), a)`) placed in the target's TLS sections (`object.thread_local_data` / `object.thread_local_zero`, e.g. ELF `PT_TLS` `.tdata`/`.tbss` accessed via `%fs:tpoff` or `R_X86_64_GOTTPOFF`, C11 `_Thread_local`, or Mizu's per-thread `tlsBase`).
  > Marking a valueless external global pointer declaration with `std.static.thread_local` declares an external thread-local symbol (`I-Extern`).
  > At runtime, converting the handle yields the address of the calling thread's private copy; taking its address does not alias any other thread's copy.
- **[MEM-Volatile] Volatile Memory Access:**  
  $$
  \mathrm{std.pointers.load\_volatile}(p) : T, \quad \mathrm{std.pointers.store\_volatile}(p, v : T) \quad \text{carry } \mathrm{EffectKind.volatile\_io} \text{ on } \text{EffectEdge}
  $$
  > **In Plain English:** Volatile loads and stores are observable side effects for MMIO, device registers, and signal/interrupt boundaries: no pass may eliminate, hoist, sink, merge, or reorder a volatile access relative to another volatile access or observable OS effect.
- **[MEM-Atomic] Lock-Free Atomic Memory Operations:**  
  $$
  \mathrm{std.atomics}.\{\mathtt{fence}, \mathtt{load}, \mathtt{store}, \mathtt{exchange}, \mathtt{compare\_exchange\_strong}, \mathtt{compare\_exchange\_weak}, \mathtt{compare\_exchange\_128}, \mathtt{fetch\_add}, \mathtt{fetch\_subtract}, \mathtt{fetch\_and}, \mathtt{fetch\_or}, \mathtt{fetch\_xor}\}
  $$
  > **In Plain English:** `std.atomics` provides portable C11-memory-model lock-free atomic operations parameterized by an always-comptime memory ordering type (`std.atomics.ordering`, aliased to Level-0 `compiler.atomic_ordering`: `relaxed`, `acquire`, `release`, `acquire_release`, `sequentially_consistent`) over 8-, 16-, 32-, and 64-bit integer/pointer types, plus double-width 128-bit compare-and-swap (`compare_exchange_128`, generic over its 64-bit half word `Tword` so 32-bit targets without optional `u64` remain valid, lowering to `lock cmpxchg16b` on x86-64 and matching atomic opcodes on Mizu).
  > Every atomic operation threads through `EffectEdge`, lowering to native hardware instructions in `architecture.x86.doir`, Mizu VM atomic opcodes in `architecture.mizu.doir`, and host atomics in `DOIRcore`.
- **[MEM-String] String Literal Storage:**  
  $$
  \langle c : \tau = \texttt{"..."} \rangle \rightsquigarrow c \text{ is a comptime pointer to read-only comptime memory holding the UTF-8 bytes and a zero byte}; \qquad \mathrm{std.comptime\_to\_runtime}(c) \text{ is ill-formed}
  $$
  > **In Plain English:** A string literal is a compile-time value holding UTF-8 bytes and a terminating zero byte in read-only comptime memory, never silently emitted into the output binary.
  > Passing a raw string literal directly to `std.comptime_to_runtime` is ill-formed (`MEM-Escape`): to move string bytes to runtime, allocate storage explicitly with `std.static.allocate_read_only` (or emit into `object.read_only` at level 1) and convert that static pointer instead.
  > Writing through a string literal is undefined (`MEM-Access`).
- **[MEM-Comptime] Comptime Memory:**  
  $$
  \frac{\text{a memory primitive executes during } \text{cmp}(n) \text{ (C-Interpret)}}{\text{it acts on the host's comptime memory, laid out for the target (H-Target), and its pointer results are Comptime}}
  $$
  > **In Plain English:** The comptime interpreter has a stack and a heap of its own, provided through the `HostServices` table (`H-Services`): `std.stack`, `std.os.heap`, `std.pointers.load`, `store`, `load_field`, `store_field`, `offset`, `element_pointer` and `difference` all work there, with target sizes, alignments and byte order, so a metaprogram can build a dynarray or a hash table.
  > Comptime stack memory lives as long as the interpreted frame; comptime heap memory not freed by the time `cmp(n)` terminates is released then (`L-Freeze`).
- **[MEM-Escape] Comptime Pointers Stay in Comptime:**  
  $$
  \frac{v \text{ points into comptime stack or heap memory}}{\mathrm{std.comptime\_to\_runtime}(v),\ \text{a store of } v \text{ into static storage, and } \mathrm{std.attributes.set}(\_, \_, v) \text{ are ill-formed}} \qquad \frac{\text{AlwaysComptime} \in \text{Flags}(\text{TypeOf}(v))}{\mathrm{std.comptime\_to\_runtime}(v) \text{ and a store of } v \text{ through any pointer are ill-formed}}
  $$
  > **In Plain English:** Comptime memory does not exist when the program runs or after its level finishes, so a pointer into it cannot be converted to runtime, written into a static slot's initial contents, or kept in an attribute.
  > Values with no runtime form at all — entities, types, blocks — never enter memory: they cannot be converted to runtime or stored through a pointer, comptime memory included, which is what keeps every entity id where `E-Remap` can find it.
  > They live in bindings and attributes, which are part of the store.
  > Static storage is the exception that crosses: its address is real at runtime (`MEM-Static`).

---

## 15. Diagnostics and Assertions *(Standard Library `std` Contract)*

- **[DG-Assert] Assertions Fold or Emit a Check:**  
  $$
  \mathrm{std.diagnostics.assert}(c, m) \rightsquigarrow \begin{cases} \text{compile error naming } m & \text{Comptime} \in \text{Flags}(c) \land c = 0 \\ \text{nothing} & \text{Comptime} \in \text{Flags}(c) \land c = 1 \\ \text{emit a check that halts the program when } c = 0 & \text{otherwise} \end{cases}
  $$
  > **In Plain English:** An assertion is checked at compile time when its condition is known then, and compiled into a runtime check otherwise.
  > It is a host hook (`H-Hook`): it receives its condition as a binding (`C-Valid`), and its message `m` must be comptime, so no conversion to runtime is needed.
  > How a failed runtime check reports `m` before halting is the machine's choice.
  > A parameter line can only name a type (`Type <- FunctionType / Path`), so conditions such as "this pointer points to an aggregate" or "this index is in range" cannot be written in the declaration; they are stated as assertions at the top of the function body instead, and they hold in both worlds.
- **[DG-Contract] Preconditions and Postconditions Are Asserted:**  
  $$
  \frac{f : (a_1, \dots, a_n) \to r \quad P \text{ a condition on } a_i \text{ no type expresses}}{\text{body states } P \text{ as } \mathrm{std.diagnostics.assert}(p, m)}
  $$
  > **In Plain English:** The way to write a contract in DOIR is an assertion line, not a decorator, not a parameter type, not a comment.
  > Preconditions go at the top of the body, postconditions immediately before each `std.return`.
  > Both arguments are named bindings like any other call, so a contract is three lines: compute the condition, name the message, assert it.
  > That is the whole idiom, and it is the same idiom everywhere in the language.

  ```rust
  element_t : type = (base: std.byte_pointer, count: std.pointer_sized, index: std.pointer_sized) -> std.byte_pointer
  _ : type = std.types.never_comptime(element_t)
  export element : element_t = {
      in_range : std.u1 = std.is_less(index, count)
      message  : std.null_terminated_string = "index out of range"
      _ : _ = std.diagnostics.assert(in_range, message)
      out : std.byte_pointer = std.pointers.element_pointer(base, index)
      _ : _ = std.return(out)
  }
  ```

  The condition and message lines are the price of having no exceptions.
  They are also the only place a constraint can be written at all, and they hold in both stages: folded away when the condition is comptime, emitted as a check when it is not.
  `assert` is a host hook (`H-Hook`), so its comptime message needs no conversion to runtime.
- **[DG-Report] Reported Diagnostics:**  
  $$
  \mathrm{std.diagnostics.info},\ \mathrm{warning},\ \mathrm{error}(m, h, \ell) \;\text{ / }\; \mathrm{compiler.builder.report\_diagnostic}(s, m, h, \ell) \rightsquigarrow \text{a compiler diagnostic with severity } s\text{, message } m\text{, help } h\text{, at location } \ell
  $$
  > **In Plain English:** These are host hooks a metaprogram, pass, or `I-Language` frontend calls to report problems in the code it inspects, typically at a location from `std.meta.source_location.get` or a `libparse` CST node (`AT-Source`, `AT-Core`).
  > `compiler.builder.report_diagnostic` is the Level-0 floor counterpart usable without importing `std` (`L-Mono`, `S-Error`); `std.diagnostics.{info, warning, error}` wrap it above Level 0.
  > All three severities are emitted in order as they run (`C-Order`); an `error` makes the build fail once the current level's comptime has finished, so later errors are still reported.
  > An empty help string means no help.
- **[IL-Limit] Implementation Limits:**  
  $$
  \frac{\text{a program needs more of a resource below than the implementation allows} \quad \text{the allowance} \ge \text{its minimum}}{\text{ill-formed, reported at the item that crosses it, with a hint}}
  $$
  > **In Plain English:** An implementation may bound how deep a program nests and how much work one answer takes, but never below these minimums, and crossing a bound is a diagnostic like any other, never a crash or a hang.
  > A program within every minimum compiles on every implementation; one past a minimum may be rejected by some.

  | Tag | What is counted | Minimum |
  | --- | --- | --- |
  | `IL-Nest` | Blocks and function types written inside one another, a file's root not counted | 256 |
  | `IL-Chain` | Answers one answer waits on in a chain, each needing the next: an alias, import, deduction or comptime call (`Q-Cycle`) | 1024 |
  | `IL-Steps` | Calls and backward branches one comptime evaluation runs (`C-Interpret`) | 2^24 |
  | `IL-Memory` | Bytes one comptime evaluation allocates and has not freed (`MEM-Comptime`) | 2^26 |
  | `IL-Pack` | Elements of a pack, which bounds a recursion unrolled over one (`F-Access`) | 256 |
  | `IL-Deduce` | Type constructors applied to one another that deduction peels (`D-Assert`) | 64 |

---

## 16. Levels, Ascent, and Descent

- **[L-Tower] A Build Is a Tower of Levels:**  
  $$
  \text{levels} = \{\text{the root of each file the build names}\} \cup \{N \mid N \text{ is passed to } \mathrm{compiler.levels.make}\} \cup \{\varepsilon\}, \qquad \varepsilon = \mathtt{compiler.levels.builtin} \text{, the builtin block}
  $$
  $$
  \text{LevelOf}(e) = \text{the innermost level enclosing } e; \qquad \text{Below}(E) = \{E' \mid E \to^{+} E'\} \text{ over the edges of L-Lower}; \qquad \text{rank}(\varepsilon) = 0, \quad \text{rank}(E) = 1 + \max_{E \to E'} \text{rank}(E')
  $$
  $$
  \text{Rank}(e) = \begin{cases} \text{rank}(\text{LevelOf}(e)) & e \text{ is declared in source} \\ \text{rank}(E) & e \text{ is created during } \text{cmp}(E) \text{ (a specialization, a former result, a copy)} \end{cases}
  $$
  > **In Plain English:** A build is a set of files, one of which the build names as the program (`L-Entry`); the order the files are named in means nothing.
  > The tower is read from the files themselves (`L-Scan`).
  > Its levels are each file's root, each namespace made into a level by `compiler.levels.make`, and the builtin block, which is the level `compiler.levels.builtin`; its edges say what lowers onto what (`L-Lower`).
  > The tower is a directed acyclic graph, not a chain: `std` may lower onto x86 and SPIR-V at once, and a slang level onto SPIR-V alone.
  > A declaration belongs to the innermost level around it, so a backend namespace inside a file is a level of its own, apart from the file root that holds it.
  > A level's rank, the longest path from it down to `builtin`, is the $\text{Rank}$ every rule that compares levels reads.
  > The conventional build ranks the builtin block 0, each backend and the backends file's root 1 (the root names nothing but the builtin block, since the arguments the scan reads do not count, `L-Lower`), `std` 2, and the program 3.
  > A file brought in by `std.import` joins the level that imports it, once in each level that does (`I-Import`); one pasted by `compiler.paste_file` becomes part of the block it is pasted into (`I-Paste`).
  > Neither starts a level.
  > An entity the compiler makes while running $E$'s comptime belongs to $E$, even if it specializes a function of a lower level, so it is not caught by that level's freeze (`M-Freeze`).
  > How a build names its files is the driver's business (`O-Build`); [`reference/compiler.doir`](reference/compiler.doir) is the builtin block, and a target namespace pastes its four orthogonal layers (`reference/architecture.doir`, `reference/abi.doir`, `reference/operating_system.doir`, `reference/format.doir`) and lowers `std` onto it (`OS-Target`).
- **[L-Scan] The Tower Is Found Before Ascent:**  
  $$
  \text{before any } \text{sema}(E)\text{, the scan reads every call written } \mathrm{compiler.levels.make}(b),\ \mathrm{compiler.levels.this\_file}() \text{ or } \mathrm{compiler.levels.lower\_to}(f, t, s) \text{ and resolves } b, f, t \text{ by name alone}
  $$
  $$
  \text{ill-formed if such a call is not at level scope (L-Freeze) or is in an imported file;}\ b \text{ names nothing the scan can resolve;}\ f \text{ or } t \text{ names no declaration whose value is such a call } (t \text{ may be } \mathtt{compiler.levels.builtin});\ \text{a name resolves twice; or the edges form a cycle}
  $$
  > **In Plain English:** Ascent needs the tower before it can analyse anything: which levels a name may be found in (`R-Unqual`), what freezes before what (`L-Freeze`), and which targets a level is evaluated for (`T-Split`).
  > The tower cannot come out of comptime, which needs all of that to run, so a scan reads it from the source first.
  > `make`, `this_file` and `lower_to` are ordinary comptime calls, but the scan reads them before anything is evaluated, so they are held to what the scan can see:
  >
  > - They are written at level scope, in a file's root or a namespace, never in a function body, a block or an `std.if` branch, and with the callee spelled out: a wrapper or alias of `compiler.levels.make` is not recognised.
  > - Every argument the shape of the tower depends on is a name that leads, through declarations alone, to a namespace or to one of these calls.
  >   The scan resolves these names across the root namespaces of every file in the build, ignoring levels, since levels are what it is computing.
  >   A name it finds twice is an error, not a choice.
  > - An imported file arrives finished (`I-Import`), so it cannot shape its importer's tower.
  >   A file pasted by `compiler.paste_file` is read as if written in place (`I-Paste`), so it can.
  >
  > These arguments are read by the scan, not referenced by the level they are written in, so a backends file may name `std.level` without breaking `L-Mono`.
  > The `passes` argument does not shape the tower; it is ordinary comptime, read by descent, as a `check` call is read by semantic analysis (`L-Sema`).
  > A cycle among the edges, explicit or implicit (`L-Lower`), is reported by the scan, naming the levels on it, rather than surfacing later as a query cycle (`Q-Cycle`).
  > The price is that a level cannot be computed: none is made in a loop or behind `std.numbers.integer_available`.
  > Within the tower, `T-Optional` and `C-Splice` answer "use it if it is there" instead.
- **[L-Lower] Edges Lower One Level onto Another:**  
  $$
  \frac{e \vdash s \Downarrow \pi}{\langle c : \mathtt{compiler.level} = \mathrm{compiler.levels.lower\_to}(f, t, s) \rangle \rightsquigarrow \text{an explicit edge } F \xrightarrow{\pi} T \quad (F, T \text{ the levels } f, t \text{ name};\ F \ne \varepsilon;\ \text{Alias}(c) := f)}
  $$
  $$
  E \text{ has no explicit edge} \implies E \to E' \text{ with no passes for each level } E' \ne E \text{ holding a declaration } E \text{ names}, \text{ and } E \to \varepsilon \text{ if there is none}
  $$
  $$
  \text{targets} = \{\sigma \mid \sigma \xrightarrow{\pi} \varepsilon \text{ is explicit}\}; \qquad \text{Targets}(E) = \{\sigma \in \text{targets} \mid \sigma = E \lor \sigma \in \text{Below}(E)\}
  $$
  $$
  \text{for } \sigma \in \text{Targets}(E) \setminus \{E\}\text{: } \text{next}_\sigma(E) = \begin{cases} \text{the head of } E\text{'s one explicit edge whose head reaches } \sigma & E \text{ has explicit edges} \\ \text{the highest-ranked head of its edges that reaches } \sigma & \text{otherwise} \end{cases} \qquad \text{two candidates} \implies \text{ill-formed}
  $$
  > **In Plain English:** `lower_to(f, t, passes)` says that level `f` is lowered onto level `t` by `passes`.
  > It may be written in any file at level scope, so neither end has to write it: a portable `std` never names a backend, and the backends file, or a file of the build's own, says how `std` lowers onto each backend.
  > A backend lowers onto `builtin`, the builtin block, with its own passes, such as register allocation and encoding.
  > The levels that do are the build's **targets**, the levels descent emits code for (`T-Value`).
  >
  > Most levels write no edge.
  > One with no explicit edge lowers, with no passes, onto every level it names something in: a program onto `std`, a library onto `std`.
  > If it names nothing outside itself and the builtin block, it lowers onto `builtin`.
  > Names in a file it imports count too (the scan follows an import whose path is bound at level scope to a string literal).
  > The arguments of `make`, `this_file` and `lower_to` do not count.
  > A name that two levels both answer, such as `machine` in a build with two backends, cannot give an implicit edge (`L-Scan`); write the edges explicitly instead.
  >
  > Lowered for target $\sigma$, a level has one way down, $\text{next}_\sigma$.
  > An edge with passes runs them, rewriting the level's entities into its head's (`L-Erase`).
  > An edge with no passes hands the level's entities to its head as they are, to be lowered by the head's own edge: a program over `std` is already written in `std`'s terms.
  > An edge whose head reaches no target only makes the head visible (`R-Unqual`, `L-Mono`); nothing descends along it, so a backend that names a shared helper level writes `lower_to(x86, helpers, "")` beside its edge onto `builtin`.
  > Two explicit edges with the same ends are ill-formed, and so are two explicit edges of one level that both reach the same target.
- **[L-Sema] A Level Checks Its Own Entities:**  
  $$
  \frac{e \vdash s \Downarrow \kappa}{\langle c : \mathtt{compiler.level} = \mathrm{compiler.levels.check}(t, s) \rangle \rightsquigarrow \kappa \in \text{checks}(T) \quad (T \text{ the level } t \text{ names};\ T \ne \varepsilon;\ \text{Alias}(c) := t)}
  $$
  $$
  \text{sema}(T) \text{ demands } \text{check}(\kappa, x) \text{ for each } \kappa \in \text{checks}(T) \text{ and each entity } x \text{ of } T \text{ carrying } \kappa\text{'s components}
  $$
  $$
  \text{ill-formed if such a call is not at level scope or is in an imported file, or if } \kappa \text{ names no check (L-Bind)}
  $$
  > **In Plain English:** The two halves of a level's compilation are both declared.
  > `check(t, name)` adds one check to the semantic analysis level `t` runs over its own entities during ascent, beyond the rules of this specification, which every level obeys; `lower_to(t, u, passes)` says how `t` is lowered onto `u` during descent (`L-Lower`).
  > A level that wants its code checked — a teaching language that forbids recursion, a shading level that forbids heap allocation — says so with checks rather than by editing the compiler.
  >
  > A check is a query, not a pass.
  > $\text{checks}(T)$ is itself a query, collecting the `check` calls that name $T$, and $\text{sema}(T)$ demands it when it starts.
  > It then demands $\text{check}(\kappa, x)$ for each entity $x$ of $T$ that carries $\kappa$'s component set, so each result is memoized per entity and re-runs only when what it read changes.
  > Its diagnostics are the level's.
  > A level may be given several checks; they run in no order, so one that needs another's result demands it.
  > Since the calls are not read by the scan (`L-Scan`), the list of checks never shapes the tower, but it must still be found without running anything: each call is written at level scope, with the callee spelled out, and not in an imported file, which arrives finished (`I-Import`).
  > Its name must fold without $T$'s own comptime; one that needs it is a cycle (`Q-Cycle`).
  > The builtin block's analysis is the compiler's own, so `builtin` cannot be given a check.
  >
  > Checks are named by string because a backend sits directly on `builtin`, so there is no level below it whose code could implement one.
  > A name is one the compiler provides (`H-Boot`) or one `compiler.levels.bind_pass` binds (`L-Bind`).
- **[L-Bind] A Function Can Be a Check or a Pass:**  
  $$
  \frac{e \vdash s \Downarrow \nu}{\langle c = \mathrm{compiler.levels.bind\_pass}(f, s) \rangle \rightsquigarrow \nu \text{ names the function } f \text{ as a check (L-Sema) or pass (L-Lower) build-wide} \quad (\text{Alias}(c) := f)}
  $$
  $$
  \text{ill-formed if such a call is not at level scope; if } f \text{ is not a function; if } \nu \text{ is a name the compiler provides or another bound function's; or if } \nu \text{ is named by a check on } T \text{ with } \text{LevelOf}(f) \notin \text{Below}(T)\text{, or in the passes of an edge } F \to T \text{ with } \text{LevelOf}(f) \notin \{T\} \cup \text{Below}(T)
  $$
  > **In Plain English:** `bind_pass(f, name)` (and `bind_query` / `bind_frontend`), whose first parameter `T` is deduced from `f` and so never written (`D-Deduce`), binds `name` the way the compiler binds the checks and passes it provides: a `check`, `lower_to`, or `block_passes` attribute may name it in any file, and cannot tell it from a builtin one.
  > A bound function is comptime of its own level, so that level must already be frozen when it runs (`L-Freeze`): below the level a check analyses, and at or below the head of the edge a pass lowers along.
  > A backend that lowers `std` onto itself writes the pass in its own level, which cannot name `std.meta` (`L-Mono`), so `bind_pass` is a floor name (`H-Boot`).
  > Unlike `make` and `lower_to` (`L-Scan`), `bind_pass`, `bind_query`, and `bind_frontend` do not shape the tower, so they are **permitted at level scope inside imported library files** (`I-Import`, such as `std/optimize.doir`, coroutine libraries, or `I-Language` frontends), joining the importer's level once the import finishes; calling them inside a function body or runtime block remains ill-formed.
  > Because it runs once per entity or over the whole store, the compiler compiles bound functions to native machine code through its DOIR-source JIT host (`H-Host`) and calls them directly over flat-slice ECRS queries (`AT-Query`) so library passes execute at native speed without changing semantics (`H-Det`).
  > Register allocation is pluggable under the same contract: `assign_registers` is not sealed to a built-in allocator, so any target's `machine.schedule` may invoke a `bind_pass` allocator (or override `assign_registers`) that writes the Level-0 `PhysicalRegister`, `FrameLayout`, and `StackOffset` attributes (`REG-Phys`).
- **[OPT-Block] Library-Supplied & Block-Level Optimization Passes:**  
  $$
  \frac{B : \text{Block} \quad C_{\text{BlockPasses}}(B) = \langle \nu_1, \dots, \nu_k \rangle}{\text{descent runs bound passes } \nu_1, \dots, \nu_k \text{ (L-Bind) scoped strictly to } B\text{'s IR subgraph before } \mathtt{assign\_registers}}
  $$
  > **In Plain English:** Optimization is not an opaque hardcoded CLI flag like `-O2`: optimization suites live in importable DOIR libraries such as `std/analysis.doir` (memoized `Q-Library` CFG, dominators, liveness, and alias queries reading `AT-Core` `AliasScope`/`NoAlias`/`TbaaType`), `std/aegraph.doir` (a Cranelift-style acyclic e-graph pass over pure SSA expressions preserving CFG and `EffectEdge` skeletons), `std/optimize.doir` (`optimize.pipelines.{none, basic, standard, aggressive, size, constant_time}` passed to level-scope `compiler.levels.lower_to`, `L-Scan`, `O-Build`), or custom domain-specific/sanitizer libraries — all operating at O(uses) speed over `compiler.builder`'s incremental def-use index (`IR-Build`).
  > In addition, any library or program can attach the pinned `block_passes` attribute (ID 18) to an individual block entity via `optimize.attach`, `optimize.{none, basic, standard, aggressive, size, constant_time, unroll}`, or `std.attributes.set` (`AT-Core`).
  > During descent, the pass runner queries blocks carrying `block_passes` and runs each attached pass strictly on that block's IR subgraph — enabling per-block optimization policies (hot-loop unrolling, domain-specific algebraic fusion, GC write-barrier elision, or disabling transforms on security-critical blocks) with zero hardcoded optimization logic in the compiler core.
- **[L-Mono] Downward References Only:**  
  $$
  \forall e' \in \text{refs}(e), \quad \text{LevelOf}(e') \in \{\text{LevelOf}(e), \varepsilon\} \cup \text{Below}(\text{LevelOf}(e)) \qquad (\text{so } \text{Rank}(e') \le \text{Rank}(e))
  $$
  > **In Plain English:** Code in a level can use what is in it or below it, never what is above it or beside it.
  > A level with no explicit edge lowers onto whatever it names (`L-Lower`), so for it the rule only rules out cycles (`L-Scan`).
  > It bites in a level whose edges are written out, such as a backend that names `std`.
  > The arguments the scan reads are not references (`L-Scan`).
  > Two backends do not see each other's helpers unless an edge says so; within one level, what keeps targets apart is liveness (`T-Live`), not naming.
- **[L-Stage] Stratified Ascent:**  
  $$
  \text{Semantic analysis (this specification's rules and the checks of L-Sema) and comptime run up the tower: } \text{sema}(E); \text{cmp}(E) \text{ starts only once } \text{cmp}(E') \text{ has terminated for every } E' \in \text{Below}(E)
  $$
  > **In Plain English:** Compilation proceeds from the ground up: a level is analysed and evaluated only once everything below it has frozen.
  > Two levels neither of which is below the other are independent, and may be evaluated in either order or at once.
  > Descent then lowers from the top down, once per target, along the edges and passes of `L-Lower`.
- **[L-Freeze] Query Readiness:**  
  $$
  \text{Inside } \text{cmp}(n)\text{: an evaluation started by the level-scope declaration at lexical position } k \text{ sees exactly the level-}n \text{ store effects written before } k \text{ (}\text{C-Order}, \text{M-Lexical).}
  $$
  $$
  \text{Outside level } n\text{: a query against level } n \text{ is defined} \iff \text{cmp}(n) \text{ has terminated.}
  $$
  > **In Plain English:** Within a level, modifiers and other comptime effects are computed top to bottom, and each comptime read sees the level as it stands at that line.
  > A level-scope declaration is one in a file's root or in a namespace at any depth, as every modifier line in `standard.doir` is; a line inside a function body or block is not one.
  > A comptime evaluation keeps the position of the level-scope line that started it, even while it runs function bodies written elsewhere.
  > Every other reader (higher levels, descent, the host) waits until the level has finished and frozen, then sees one final answer.
  > An implementation that memoizes therefore keys in-level reads by $\langle e, k \rangle$, and reads of a frozen level by $e$ alone.
  > A level over more than one target adds the target to both keys (`T-Split`).
  > One that evaluates in lexical order keeps the same positioned logs and folds them at each read, so the answers are the same.
- **[L-Erase] Lowering Retires a Level:**  
  $$
  \text{After lowering level } E \text{ for target } \tau: \quad \text{LevelOf}(e) = E \implies \tau \in \text{Lowered}(e) \;\land\; \text{no rewrite, allocation, or emission for } \tau \text{ in a level of Below}(E) \text{ reads } e
  $$
  > **In Plain English:** Lowering rewrites a level's program into entities of the level below it on the way to a target $\tau$ (`L-Lower`).
  > The original entities are not deleted: they keep their ids and level and still answer queries (types, flags, source locations, attributes).
  > They are retired under $\tau$, which adds $\tau$ to their `Lowered` relation: `L-Mono` already forbids lower entities from referencing them, and from now on nothing that runs below the level for $\tau$ reads them, so they can no longer affect lower levels on that target.
  > Because retirement is tracked per target, lowering for $\tau_1$ leaves entities unretired and readable for $\tau_2$'s descent.
  > A level handed down by an edge with no passes is retired with the head it was handed to.
- **[L-Entry] A Program Is a Script:**  
  $$
  \text{The root block of the program file (the file the build names as the program, L-Tower) runs in lexical order from its first declaration to its terminator on each of the build's host targets (T-Value).}
  $$
  > **In Plain English:** A DOIR program needs no `main`.
  > On the build's host target (`compiler.levels.set_host`), its outermost block is executed like any other block, so it ends with `std.halt()` (`WF-Term`).
  > Its comptime lines fold as they are reached (`C-Order`); the rest is the program's entry code.
  > A build has one host, or one per slice of a bundle (`O-Bundle`): the slices are alternatives, so each runs the whole script, and only one of them runs on a given machine.
  > For every other target (such as SPIR-V or shader targets, `T-Device`), the program file contributes exported functions and entry points (`compiler_impl.export_entry`, `T-Bridge`) rather than an executable top-level script, so their roots need no terminator (`WF-Term`).
  > Files below the program and files it imports contribute names, not code: every top-level line in them must fold or be a declaration, and their roots are never executed.
- **[L-Embed] An Embedder May Call One Declaration:**  
  $$
  \mathrm{compile}(f) \rightsquigarrow \text{cmp of every declaration } f \text{ reaches (R-Order)}; \quad \text{every function } f \text{ may call is compiled before its first call}; \quad \text{no other root statement runs}
  $$
  > **In Plain English:** A program embedded in another one need not run as a script.
  > The embedder may instead ask for one function and call it, as a scripting host calls a handler by name.
  > Compiling it evaluates the comptime of what it reaches, as demand always does (`R-Order`), and compiles what it calls, all at once or each callee on its first call; the root's runtime lines never run, so its root needs no terminator (`WF-Term`).
  > The answers are those the whole program would give: a comptime line the function does not reach has no effects it could see (`C-Order`).
  > Asking for every declaration at once is the same as compiling the whole file without running it.

---

## 17. Targets

- **[T-Value] Levels Are Values:**  
  $$
  \frac{e \vdash b \Downarrow N \quad \text{Namespace} \in \text{Flags}(N)}{\langle t : \mathtt{compiler.level} = \mathrm{compiler.levels.make}(b) \rangle \rightsquigarrow t \text{ names the level } N} \qquad \frac{}{\langle t : \mathtt{compiler.level} = \mathrm{compiler.levels.this\_file}() \rangle \rightsquigarrow t \text{ names the root of the file it is written in}}
  $$
  $$
  \tau_1, \dots, \tau_n = \text{the targets (L-Lower)} \quad (n \ge 0); \qquad n = 0 \implies \text{the compiler adds its default backend } D \text{ with } D \xrightarrow{\pi_D} \varepsilon\text{, and every edge onto } \varepsilon \text{ goes onto } D \text{ instead}
  $$
  $$
  \text{hosts} = \begin{cases} \{\tau_1\} & n \le 1 \\ \text{the targets of the bundle (O-Bundle)} & n > 1 \land \text{a bundle exists} \\ \{\text{the one target passed to } \mathrm{compiler.levels.set\_host}\} & n > 1 \land \text{no bundle exists} \end{cases} \qquad n > 1 \land \text{no bundle} \land \text{no or several targets passed to } \mathrm{compiler.levels.set\_host} \implies \text{ill-formed}
  $$
  > **In Plain English:** A `compiler.level` is a value naming a level of the tower: `compiler.levels.make` makes a namespace one, `this_file` names the root of its own file, and `lower_to` joins levels with edges.
  > A backend's namespace provides the `machine` types, `compiler_impl` hooks and `std` bodies; it becomes a target by lowering onto `compiler.levels.builtin` with its passes, and descent and emission run once per target.
  > There is no build-wide fallback schedule: every pass belongs to an edge.
  > One build can have x86 and SPIR-V targets at once.
  > With one target it is the host; with several, `compiler.levels.set_host` marks the one that runs the program's root (`L-Entry`), and leaving it out or marking two is an error.
  > A bundle makes each of its targets a host of its own slice instead (`O-Bundle`), so a build with one needs no `set_host`.
  > The host mark is read by descent, not by the scan, so it may be written in any level.
  > A build with no target gets one by default, supplied by the compiler with that backend's own passes: the backend native to the machine the compiler runs on, paired with the operating system the compiler runs on (`OS-Target`), or Mizu with the freestanding one if the compiler cannot tell what they are.
  > The default backend is the intrinsic host target when the implementation has one (`T-Intrinsic`), and its passes are the implementation's own.
  > Whatever would have lowered straight onto `builtin` lowers onto it instead, and it is the host.
  > Where this specification indexes descent by $\tau$ (`Lowered`, `VirtualRegister`$_\tau$, `T-Live`, `T-Bridge`), $\tau$ ranges over the targets.
- **[T-Live] Declarations Are Live for a Target Set:**  
  $$
  \frac{e \vdash a \Downarrow d \quad e \vdash s \Downarrow \sigma}{\langle c : \_ = \mathrm{std.targets.compile\_for}(a, s) \rangle \rightsquigarrow \text{On}(d) := \text{On}(d) \cup \{\sigma\}; \quad \text{Alias}(c) := d}
  $$
  $$
  \text{Live}(e) = \begin{cases} \text{Targets}(E) & e \text{ is the root of level } E \\ \text{On}(e) \cap \text{Live}(\text{Parent}(e)) & \text{On}(e) \ne \varnothing \\ \text{Live}(\text{Parent}(e)) & \text{otherwise} \end{cases}
  $$
  $$
  e \text{ is lowered for every } \tau \in \text{Live}(e); \qquad \text{Live}(e) = \varnothing \land e \text{ is not always-comptime} \implies e \text{ is dead, and reported}
  $$
  > **In Plain English:** $\text{On}(e)$ is the set of targets passed to `std.targets.compile_for` with $e$.
  > A level is live for the targets below it, and a target for itself, so x86's bodies are never lowered for SPIR-V.
  > A level that reaches no target, such as a file root holding only level declarations, is live for none: only always-comptime declarations, which are never lowered, may live there.
  > Like `set_symbol_name` (`M-SymbolName`), `compile_for` mutates the declaration it is given rather than making a copy: it goes through aliases (`M-Alias`), takes effect at its lexical position (`C-Order`) and is folded at freeze, is idempotent and order-independent (`M-Idempotent`, `M-Commute`), is never removed as dead code (`M-Impure`), and cannot touch a frozen declaration, one from a lower level or an imported file (`M-Freeze`).
  > `compile_for(kernel, targets.spirv)` says a declaration or namespace is lowered only for that target, and a second call adds a second target; a declaration never passed to it is lowered for every target its enclosing declaration or namespace is, so everything inside a spirv-only function or namespace is spirv-only too.
  > A declaration live for no target in the build — the targets passed for it exclude every target its parent is live for — is dead and reported as such.
  > A reference to a declaration that is not live for the target currently being lowered is not automatically an error: if the callee is live for some other target of the build, the call crosses targets and is lowered as a bridge (`T-Bridge`); if it is live for none, it is an error naming the declaration and the target.
- **[T-Split] Shared Levels Are Evaluated per Target:**  
  $$
  \text{key}(\text{cmp}(e)) = \begin{cases} \langle \kappa, \tau \rangle,\ \tau \in \text{Targets}(\text{LevelOf}(e)) & |\text{Targets}(\text{LevelOf}(e))| > 1 \\ \kappa & \text{otherwise} \end{cases} \qquad \kappa = \langle e, k \rangle \text{ in level, } e \text{ once frozen (L-Freeze)}
  $$
  > **In Plain English:** A level over several targets is parsed once, but its compile-time answers depend on the target's widths and byte order (`H-Target`), so its comptime evaluation is keyed by target as well as by entity and position, and lookup sees a different set of levels under each (`R-Unqual`).
  > An evaluation whose recorded dependencies include no entity of a target cannot depend on which one it runs for, so one memo answers every target's key and the evaluation runs once; only evaluations that read a target run per target.
  > Source declarations are never copied per target: one entity serves them all, with one `Parent` (`WF-Par`) and one name (`WF-Unique`), and what differs per target is its comptime answers (keyed above), whether it is lowered (`T-Live`) and its descent components (`VirtualRegister`$_\tau$, `PhysicalRegister`$_\tau$, and whether $\tau \in$ `Lowered`).
  > Layout-dependent type constructors (`pointer`, `array`, `function_pointer`) are memoized per layout equivalence class under `TF-Memo`, sharing type entities among targets with identical pointer widths and alignments.
  > An entity created while running `cmp` belongs to the level and the target that created it.
- **[T-Device] A Target Is a Backend, Not a Device Class:**  
  $$
  \text{each target } \tau_i \text{ (L-Lower) is a backend in its own right, with its own signature } \text{sig}(\tau_i) \text{ (T-Sig)}
  $$
  > **In Plain English:** The language knows nothing about CPUs and GPUs.
  > A build's targets are whatever lowers onto `builtin` — x86, wasm, SPIR-V — and each is just a level with its own passes.
  > Two targets are interchangeable only to the extent their signatures agree on calling convention, register classes and memory; the compiler never assumes they do.
  > A dialect of another target, slang over SPIR-V say, need not be a target at all: it can be a level that lowers onto SPIR-V with passes of its own, so the tower, not a hardware category, says what reaches what.
  > Two targets share encoder code by both lowering onto a level that holds it (`L-Lower`).
  > Whether any two targets can call each other is declared by the levels (`T-Bridge`), not guessed.
- **[T-Bridge] Calls Across Targets Are Lowered as Bridges:**  
  $$
  \frac{c : \text{Call} \quad \tau = \text{the target being lowered} \quad \tau \notin \text{Live}(f) \quad \text{Live}(f) = \{\sigma\} \quad f = \alpha(\text{Call}(c))}{\tau \text{ lowers } c \text{ through its hook } \mathtt{compiler\_impl.bridges.}\sigma\mathtt{.call}(f, c) \text{, and } \sigma \text{ emits } f \text{ through its hook } \mathtt{compiler\_impl.export\_entry}(f)}
  $$
  $$
  \tau \notin \text{Live}(f) \;\land\; |\text{Live}(f)| > 1 \implies \text{ill-formed}; \qquad \tau, \sigma \text{ slices of one bundle (O-Bundle)} \implies \text{a call from } \tau \text{ to } f \text{ live only on } \sigma \text{ is ill-formed}
  $$
  > **In Plain English:** Calling code that lives on another target is not a branch.
  > Each backend declares its own half of every crossing.
  > The callee's backend supplies `compiler_impl.export_entry`, which emits a function as an entry point other targets can reach.
  > The caller's backend supplies, for each target $\sigma$ it can call, a namespace `compiler_impl.bridges.`$\sigma$ whose `call` hook marshals the arguments and the result — a register shuffle, a copy to a buffer, a kernel launch — and invokes that entry point; the compiler uses it in place of `compiler_impl.call`.
  > The hook inspects call arguments using the level-0 builtins `compiler.argument_count` and `compiler.argument`, since a backend cannot reference `std.meta` (`L-Mono`).
  > The namespace is named after the declaration that holds $\sigma$ (`targets.spirv` gives `bridges.spirv`), so a backend needs no reference to its peer to declare it.
  > A pair with no such namespace cannot call across: the hook is a name resolved where it is used, so the absent one is reported there, naming both targets (`A-Res`).
  > An argument the hook cannot marshal makes the hook ill-formed for that call, and that diagnostic names both targets too.
  > A callee live for several targets other than the caller's is ill-formed to call across, rather than the compiler picking one: restrict it with `std.targets.compile_for`, or call a wrapper that is.
  > Two slices of a bundle never call each other, since only one of them runs; the diagnostic annotates the call and names both slices, with a hint to make the callee live on the caller's slice too.
  > A slice may still bridge to a target outside the bundle, such as a GPU.
- **[T-Order] Effects Across Targets Have No Implicit Order:**  
  $$
  \text{order}(a, b) \text{ defined} \iff \tau(a) = \tau(b) \;\lor\; \text{a bridge call (T-Bridge) establishes a synchronization edge from } a \text{ to } b
  $$
  > **In Plain English:** Within one target, lexical order still decides which effect runs first (`C-Order`).
  > Across targets it does not: a store emitted for x86 and a write emitted for SPIR-V have no defined order unless synchronized across a bridge call (`T-Bridge`).
  > A bridge call acts as an explicit barrier: caller effects preceding the bridge call are sequenced before the callee entry, and callee effects are sequenced before the bridge returns.
- **[T-Legal] Lowering Legality Is Checkable:**  
  $$
  \frac{\text{descent lowers level } E \text{ onto } H = \text{next}_\tau(E) \text{ for target } \tau}{\forall e \text{ read by an entity of } H \text{ or of a level in } \text{Below}(H):\; \text{LevelOf}(e) \in \{H, \varepsilon\} \cup \text{View}_\tau(H) \;\land\; \big(\tau \in \text{Live}(e) \lor e \text{ is always-comptime}\big) \;\land\; \tau \notin \text{Lowered}(e)}
  $$
  > **In Plain English:** After a lowering for target $\tau$, a verifier checks the result against the level it landed in: every reference names something that level, the builtin block or a level it sees under $\tau$ provides (`R-Unqual`, `L-Mono`), everything referenced that will be lowered is live for $\tau$ (`T-Live`), and nothing retired under $\tau$ by `L-Erase` is still being read.
  > A level's signature is therefore what its own declarations and the levels below it supply; `T-Sig` states the part of it `std` requires of a backend.
  > A lowering that fails this check is a compiler bug, and the unified verifier (`doir.core.verify`, sharing `--verify-passes` and `compiler.builder.verify` with `IR-Invariants`) reports it naming the offending pass and entity instead of going on to emit bytes.
  > This is what turns "levels behave like dialects" from a convention into a property that can be tested.
- **[T-Sig] Target Signature Satisfaction:**  
  $$
  \frac{\text{Level } L \text{ stacked over target } S}{\forall n \in \text{sig}(L), \quad S \text{ provides } n}
  $$
  > **In Plain English:** When a level sits on top of a lower target (such as a hardware platform or an OS runtime), the target must provide every name required by the higher level's interface.
  > If any are missing, compilation fails.
  > Here $S$ is a target's backend namespace, and the check is made once per target: a name one backend lacks makes the level above ill-formed for that target alone, and the level is still lowered for the others (`T-Live`).

  The minimum every backend namespace must provide for `std` to sit over it, which is $\text{sig}(\mathtt{std})$; names are relative to the namespace (`x86_backend.machine.u1`).
  A backend may provide more, and a build without `std` makes a level of a namespace that provides exactly what its program names.

  | Name                                 | Requirement                                                                                          |
  | ------------------------------------ | ---------------------------------------------------------------------------------------------------- |
  | `machine.u1`                         | 1-bit unsigned type; the result of comparisons and logical operations.                               |
  | `machine.u8`                         | 8-bit unsigned type; `std.byte`.                                                                     |
  | `machine.u32` or `machine.u64`       | Unsigned type as wide as a target pointer: `u32` on 32-bit targets, `u64` on 64-bit targets.         |
  | `machine.pointer_sized`              | Alias of that pointer-width type; the layout of every pointer (`M-Ctor`).                            |
  | `machine.pointer_difference`         | Signed type as wide as a target pointer (`compiler.signed_base_type`, `S-Numeric`), distinct from `machine.pointer_sized`; the operand of pointer offsets and the result of differences. |
  | `machine.byte_order`                 | `compiler.pointer_sized` constant: `0` little-endian, `1` big-endian; the byte order of every value in memory, comptime memory included (`H-Target`). |
  | `compiler_impl.prologue`, `epilogue`, `pass_arguments`, `call`, `emit_return` | The calling-convention hooks below, declared as the root `compiler_impl` namespace.                  |

  Functions that are not inlined or evaluated away at comptime are emitted through the calling-convention hooks in `compiler_impl`, specified in [`reference/abi.doir`](reference/abi.doir) (paired with the ISA primitives of [`reference/architecture.doir`](reference/architecture.doir)).
  `function` and `call` are `compiler.entity` handles; deduced parameters are omitted at call sites (`D-Deduce`).

  | Primitive                       | Signature                                                     | Semantics                                                                                                                         |
  | ------------------------------- | ------------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------- |
  | `compiler_impl.prologue`        | `(function: compiler.entity)`                                 | Frame setup immediately below `function`'s entry label, including saving the return address if the machine keeps it in a register. |
  | `compiler_impl.epilogue`        | `(function: compiler.entity)`                                 | Frame teardown below `function`'s exit label, ending in the return to the caller.                                                 |
  | `compiler_impl.pass_arguments`  | `(call: compiler.entity, i: machine.pointer_sized)`           | Places argument `i` of `call` where the calling convention assigns it.                                                            |
  | `compiler_impl.call`            | `(function: compiler.entity, call: compiler.entity)`          | Passes every argument of `call`, then transfers to `function`'s entry label, recording the return address.                        |
  | `compiler_impl.call_indirect`   | `(target_register: compiler.assembler.register, call: compiler.entity)` | Indirect call through a runtime function pointer in `target_register` (`FP-Call`).                                                |
  | `compiler_impl.tail_call`       | `(function: compiler.entity, call: compiler.entity)`          | O(1)-stack sibling jump after running defers and frame teardown (`B-Tail`).                                                       |
  | `compiler_impl.tail_call_indirect` | `(target_register: compiler.assembler.register, call: compiler.entity)` | O(1)-stack indirect sibling jump after frame teardown (`B-Tail`, `FP-Call`).                                                 |
  | `compiler_impl.emit_return`     | `(T: deduced type, value: T, function: compiler.entity)`      | Jumps to `function`'s exit label, routing all exit paths through a single epilogue, with `value` in the return register.          |

  A backend in a build with more than one target also supplies the bridge hooks of `T-Bridge`: `compiler_impl.export_entry(function)`, with the signature of `prologue`, which emits a function other targets can call, if any other target calls into it, and `compiler_impl.bridges.`$\sigma$`.call(function, call)`, with the signature of `call`, which replaces `compiler_impl.call` for a callee that lives only on target $\sigma$, for each target $\sigma$ it calls into.
  A pair that declares nothing cannot call across, and no special rule is needed to catch that: the hook is resolved where it is used, so an absent one fails there (`A-Res`, `T-Optional`).
  An architecture that emits target-defined relocation kinds `>= 64` (`O-Fixup`) may also supply the optional hook `compiler_impl.apply_relocation(section: compiler.section, offset: compiler.pointer_sized, kind: compiler.pointer_sized, target_addr: compiler.pointer_sized, place_addr: compiler.pointer_sized, addend: compiler.pointer_sized) -> compiler.bit`, which `place_sections` and `jit_load_memory` call to patch intra-object fixups before leaving unresolved (`0`) relocations to the format writer.

  Types are reached through the `machine` namespace (`R-Unqual`).
  The compiler calls the `compiler_impl` hooks itself while lowering a function.
  Their signatures name only `compiler` and `machine` entities, so `L-Mono` holds: the entity handle they take is `compiler.entity`, which `std.meta.entity` aliases.

  Beyond the table, the architecture layer ([`reference/architecture.doir`](reference/architecture.doir)) supplies the body of every minimal `std` primitive not given a software body by `standard.emulated.doir` (`I-Extern`), and the ABI layer ([`reference/abi.doir`](reference/abi.doir)) declares its physical register classes (`REG-Phys`, Part I §7).
  An architecture may define an emulated operation too, replacing the software body for every operand type that operation takes; the operations over both integers and floats have one prototype per kind (`N-Kind`), so an architecture replaces the integer and float bodies separately.
  Its descent passes are not in the namespace: they are the passes of its edge onto `compiler.levels.builtin` (`L-Lower`).
  The same target namespace pastes an operating system ([`reference/operating_system.doir`](reference/operating_system.doir), `OS-Sig`) and a format ([`reference/format.doir`](reference/format.doir), `O-Format`).
- **[T-Intrinsic] Baked-In Portable Target (Mizu) & Plugin-Free Native JIT:**  
  $$
  \frac{D \text{ is baked-in Mizu (or a caller-supplied DOIR-source target lowered through } \mathtt{format.jit.doir}\text{)}}{D \text{ satisfies } \text{sig}(\mathtt{std}) \text{ (T-Sig)} \land \text{sig}(\mathtt{std.os}) \text{ (OS-Sig)}\text{, and no program can tell it apart from a file-emitting target}}
  $$
  > **In Plain English:** DOIR ships **zero hand-written native machine encoders** and **zero embedded `.doir` files** in `libdoir_core`:
  > - **Baked-in Mizu** is the one universal intrinsic target built directly into the core (running on Linux, macOS, ARM64, and `wasm32-wasi`, with `libffi` closures for trap-safe native `address_of` callbacks).
  > - **Native JIT execution** (x86-64, ARM64) compiles through the real 4-layer DOIR-source backend paired with `os.comptime.doir` and `format.jit.doir` (`compiler.jit_backend`), rather than duplicating encoders in host code.
  > - Under `P-Core` (`libdoir_core`), the embedder supplies `std` and any native DOIR-source backend via disk paths, precompiled `.bin.doir` bytes, or a VFS callback.
- **[T-Optional] Optional Target Features:**  
  $$
  \frac{n \in \text{opt}(\mathtt{std}) \quad S \text{ does not provide } n}{\text{every alias of } n \text{ is absent: declaring it is well-formed, using it is ill-formed (A-Res)}}
  $$
  > **In Plain English:** Some names are optional: an architecture may provide them or not, and `std` aliases them either way.
  > This needs no special rule: an alias is only resolved where it is used (`A-Res`), so code that names an absent one fails where it uses it, with a diagnostic naming the missing feature.
  > Code that wants to adapt asks first with `std.numbers.integer_available` or `std.numbers.float_available`, which fold, and puts the use in a branch `C-Splice` discards.
  > [`reference/architecture.doir`](reference/architecture.doir) gives the exact shape each optional name must have when it is provided.

  | Optional name | Shape |
  | ------------- | ----- |
  | `machine.u16`, `machine.u32`, `machine.u64`, `machine.u128` (those not required above) | `compiler.base_type(n, n)` (queried via `std.numbers.integer_available`) |
  | `machine.i8`, `machine.i16`, `machine.i32`, `machine.i64`, `machine.i128` | `compiler.signed_base_type(n, n)`; the one as wide as a pointer is `machine.pointer_difference` |
  | `machine.f16`, `machine.f32`, `machine.f64` | `compiler.float_base_type(n, n)` (queried via `std.numbers.float_available`); `std.numbers.float_convert` and IEEE 754 operations |
  | `machine.bf16` | `compiler.bfloat_base_type(16, 16)` (distinct discriminator `ν_bfloat`, `Flags.Float | Flags.BFloat`, queried via `std.numbers.bfloat_available`) |
  | `machine.f80` | `compiler.extended_float_base_type(128, 128)` (distinct discriminator `ν_extfloat`, `Flags.Float | Flags.ExtendedFloat`, queried via `std.numbers.float_available(80)` and `std.numbers.is_extended_float`) |
  | `machine.va_list` | Opaque target-defined `va_list` storage type (aliased as `std.variadic.list`, queried via `std.variadic.available()`), lowered in pure DOIR by `compiler_impl.lower_abi` (`F-Pack`) |
  | `machine.cxx_abi` | Optional C++ ABI descriptor namespace (`mangle`, `cxx_non_trivial_indirect`, `cxx_member_sret_after_this`) supplied by `DOIR/manglers/mangle.itanium.doir` |
  | Optional `compiler_impl.lower_abi` pass | `(lowered_root: compiler.entity) -> void`: pure-DOIR ABI lowering pass invoked right before `assign_registers` (`lower_abi` schedule stage) to rewrite aggregate, multi-register, `sret`, indirect-byval, x87/`f80`, complex, and runtime-variadic (`std.variadic.*`) signatures and calls into scalar/pointer IR while preserving original pre-lowering types via `set_lowered_from` for DWARF (`REG-Phys`, `F-Pack`, `B-Tail`) |
  | Optional `compiler_impl` unwind hooks | `unwind_enter_landing_pad`, `unwind_resume`, `unwind_personality`, `unwind_resume_symbol`, `unwind_format_supported` powering exception-safe `std.defer` (`B-Defer`, `AT-Core` IDs 20 & 35); omitted targets elide unwind pads cleanly |
  | Optional `compiler_impl` alignment/wide/TLS hooks | `prologue_aligned`, `load_spill_aligned`, `store_spill_aligned`, `stack_allocate_aligned`, `load_extern_address`, `load_extern_thread_local_address`, `wide_*`, and optional `object.read_only_relocated` (`MEM-Stack`, `MEM-Static`, `I-Extern`, `O-Format`) |

---

## 18. Internal Register Management: Virtual to Physical

Both registers are components on the binding's own entity, indexed per target $\tau$ during descent (`T-Value`): `VirtualRegister`$_\tau(e)$ and `PhysicalRegister`$_\tau(e)$.

- **[REG-Virt] Internal Virtual Register Assignment:**  
  $$
  \frac{e : \text{TypeOf} \quad \tau \in \text{Live}(e) \quad \text{Valueless} \notin \text{Flags}(e) \quad \text{Comptime} \notin \text{Flags}(e) \quad \text{size}_\tau(\text{TypeOf}(e)) > 0 \quad \text{VirtualRegister}_\tau(e) = \bot}{\text{VirtualRegister}_\tau(e) := \text{freshVirtualRegister}_\tau()}
  $$
  > **In Plain English:** If a value is needed at runtime under target $\tau$ (meaning it is not completely calculated and thrown away during compilation) and occupies any bits, the compiler automatically assigns it a unique virtual register for that target.
  > In a multi-target build, virtual registers are allocated independently per target, so x86 and SPIR-V temporaries never collide.
  > Aliases never receive one of their own (they have no `TypeOf`); they share their referent's (`A-Transparent`).
- **[REG-Share] Virtual Register Sharing (`compiler.assembler.share_register`):**  
  $$
  \frac{e \vdash a \Downarrow e_1 \quad e \vdash b \Downarrow e_2 \quad v_1 = \text{VirtualRegister}_\tau(e_1) \quad v_2 = \text{VirtualRegister}_\tau(e_2)}{\mathrm{compiler.assembler.share\_register}(a, b) \rightsquigarrow \forall e' : \text{VirtualRegister}_\tau(e') = v_1 \Rightarrow \text{VirtualRegister}_\tau(e') := v_2}
  $$
  > **In Plain English:** This unsafe intrinsic forces two distinct runtime values of one type to share the exact same virtual register within target $\tau$.
  > Everything already sharing either register joins the merged one, so sharing is transitive.
  > It is unsafe because nothing checks that the two values are never live with different contents at once; if they are, the behavior is undefined (`UB`).
- **[REG-Phys] Pluggable Physical Register & Frame Mapping (`PhysicalRegister`, `FrameLayout`, `StackOffset`):**  
  $$
  \frac{e : \text{VirtualRegister}_\tau \quad v = \text{VirtualRegister}_\tau(e)}{\text{PhysicalRegister}_\tau(e) := \text{allocate}_\tau(v) \in \mathcal{R}_{\text{phys},\tau} \cup \text{SpillSlots}_\tau}
  $$
  > **In Plain English:** The register allocator for target $\tau$ maps each virtual register to a real target register (like `RAX` on x86 or `R0` on ARM), or to a stack spill slot when registers run out, and writes the resulting per-target Level-0 ECRS components (`PhysicalRegister` ID 16, `FrameLayout` ID 22, and `StackOffset` ID 23, `AT-Core`).
  > Because `lower_functions` and `compiler.assembler.{register_for, frame_size, frame_alignment, callee_saved_count, callee_saved_at, stack_offset}` read purely from those ECRS attributes, `assign_registers` is completely pluggable: the core ships a fast default linear-scan allocator (supporting explicit list-based register classes, overlapping hardware aliases via `compiler.assembler.alias_registers`, fixed-register pins via `pin_register`, and per-emitter fixed clobbers via `clobber_registers` so 1-to-1 architecture emitters work directly as inline assembly), and any target's `machine.schedule` may replace it with a custom `bind_pass` allocator (e.g., graph coloring, SSA coalescing, or a GC-aware allocator recording `GcSafepoint` stack maps) with zero core compiler changes.
  > Because `allocate` depends only on $v$, values joined by `REG-Share` share the exact same CPU register.
  > A runtime aggregate is one virtual register of its storage size; how the machine holds it is the machine's choice.

---

## 19. The Operating System *(Standard Library `std` Contract)*

`std` is to RISC-V what `std.os` is to POSIX: a small portable core that a target supplies, with software bodies for what can be written over it.
`standard.os.doir` declares it and `standard.doir` pastes it into `std` (`I-Paste`); [`reference/operating_system.doir`](reference/operating_system.doir) states what an operating system must supply, as [`reference/architecture.doir`](reference/architecture.doir) and [`reference/abi.doir`](reference/abi.doir) do for an architecture and ABI.

- **[OS-Target] A Target Is Four Orthogonal Layers (Architecture, ABI, OS, Format):**  
  $$
  \text{a backend namespace } N \text{ pasting an architecture, an ABI, an OS, and a format supplies } \mathrm{sig}(\mathtt{std}) \cup \mathrm{sig}(\text{abi}) \cup \mathrm{sig}(\mathtt{std.os}) \cup \mathrm{sig}(\text{format})\text{; their } \mathtt{std},\ \mathtt{machine}\text{, and } \mathtt{compiler\_impl} \text{ namespaces merge (R-Merge)}
  $$
  > **In Plain English:** A target is composed of four independent `.doir` files pasted into one backend namespace:
  > 1. **Architecture (`reference/architecture.doir`):** ISA instruction encodings, registers, arithmetic, memory, bitfields, volatile, and atomic primitives (e.g. `architecture.x86.doir`, `architecture.mizu.doir`).
  > 2. **ABI (`reference/abi.doir`):** calling convention, register classes, aggregate pass/return classification, C variadics, `call`/`call_indirect`/`tail_call`, and function prologues/epilogues (e.g. `abi.x86_64.sysv.doir`, `abi.x86_64.preserve_xmm.doir`, `abi.mizu.doir`).
  > 3. **Operating System (`reference/operating_system.doir`):** `std.os` bodies over native C/OS libraries (e.g. `os.linux.doir`, `os.freestanding.doir`, `os.comptime.doir`).
  > 4. **Format (`reference/format.doir`):** sections, linking/visibility tables, debug/unwind emission, and artifact writers (e.g. `format.elf.doir`, `format.mizu.doir`, `format.jit.doir`).
  >
  > None of the four layers names another; pasting all four into a target namespace merges their `std`, `machine`, and `compiler_impl` namespaces so any compatible combination works out of the box (e.g. `x86` + `sysv` + `linux` + `elf`, or `x86` + `sysv` + `comptime` + `jit`, or `x86` + `sysv` + `freestanding` + `flat`).
  > A target pastes one file per layer; pasting two of the same layer collides under `WF-Unique`.
- **[OS-Sig] Operating-System Signature Satisfaction:**  
  $$
  \frac{\text{target } S \quad n \in \mathrm{sig}(\mathtt{std.os})}{S \text{ provides } n}
  $$
  > **In Plain English:** `sig(std.os)` is every bodyless prototype of `std.os` not given a body in `std.os.emulated`: the calls of `std.os.files`, `directories`, `process`, `memory`, `time`, `threads` and `heap` that `reference/operating_system.doir` lists.
  > The others, `files.write_all`, `files.read_all`, `files.size` and `files.print`, have software bodies an operating system may replace (`I-Extern`); `threads.create` is an inline wrapper over `threads.start`, since a function pointer type cannot be written below `std` (`FP-Type`).
  > A thread entry is a DOIR function the system calls, so the backend's convention for `std.os.threads.entry_t` must be the platform's C convention; it returns nothing so any result goes back through `argument`.
  > Every `std.os` function type is never comptime, as `std.os.heap`'s are, so an emitted call is never folded away (`C-Call`).
- **[OS-Result] Results Carry Their Failure:**  
  $$
  \mathtt{std.os.result} = \mathtt{std.pointer\_difference}; \qquad r \ge 0 \implies r \text{ is the result}; \qquad r < 0 \implies -r \in \mathtt{std.os.errors}
  $$
  > **In Plain English:** A call that can fail returns its result, a byte count, a position or a handle, or the negated code of a portable failure; there is no `errno`.
  > An operating system maps its own codes onto `std.os.errors`, and one with no portable meaning onto `errors.other`.
  > A failed call leaves its arguments as they were.
  > A call that returns a pointer refuses with null instead, as `std.os.heap` does (`MEM-Heap`); one that copies a name returns its size and writes the name only when it fits with its terminator, so a result of at least the capacity asks for a larger buffer.
- **[OS-Unsupported] Absent Areas Still Bind:**  
  $$
  \frac{n \in \mathrm{sig}(\mathtt{std.os}) \quad \text{the operating system cannot provide } n}{\text{it defines } n \text{ returning } -\mathtt{std.os.errors.unsupported}\text{, null, or nothing}}
  $$
  > **In Plain English:** An operating system without files, threads or a heap still defines every name, so every symbol binds and a program that uses one fails at run time with a code it can test, as POSIX's `ENOSYS`, rather than at link time.
  > `os.freestanding.doir` is the operating system with no system at all: it stops the machine on `exit`, refuses every allocation, and fails or does nothing everywhere else.
- **[OS-Comptime] The Native Operating System Serves Comptime:**  
  $$
  \frac{\text{the interpreter runs a call of } n \in \mathtt{std.os} \text{ (C-Interpret)}}{\text{it runs the native operating system's definition of } n\text{, whatever operating system the target pairs with}}
  $$
  > **In Plain English:** As the comptime host supplies the comptime heap (`MEM-Heap`, `MEM-Comptime`), it supplies the rest of `std.os` from the operating system the compiler itself runs on: `os.linux.doir` on Linux and `os.freestanding.doir` on freestanding hosts.
  > Their C libraries are loaded into the compiler (`FP-Library`), so a metaprogram can read a file or the clock on the build machine.
  > When the native operating system is not the target's, the host evaluates its file for comptime alone: it is never lowered, and its libraries are no dependency of the program, so a freestanding or cross-target program builds on Linux.
  > Comptime answers then depend on the build machine, so `H-Det` holds only as far as its operating system answers alike, as `FP-Library` already says of native libraries.

---

## 20. Object Output

What descent emits is not one stream of bytes but a set of sections, which a format then writes as a file.
The three parts of a target each own one step: the machine encodes instructions into sections by role, the compiler keeps each function's contribution and places them, and the format writes the container, in DOIR, at comptime.
[`reference/format.doir`](reference/format.doir) states what a format must supply, as [`reference/architecture.doir`](reference/architecture.doir), [`reference/abi.doir`](reference/abi.doir), and [`reference/operating_system.doir`](reference/operating_system.doir) do for the other three backend layers.

- **[O-Section] Output Goes to Sections:**  
  $$
  \frac{e \vdash n \Downarrow \nu \quad e \vdash f \Downarrow \phi \quad e \vdash a \Downarrow \alpha \quad \alpha = 2^k}{\langle s : \mathtt{compiler.section} = \mathrm{compiler.sections.make}(n, f, a) \rangle \rightsquigarrow s \text{ names a fresh section } \nu \text{ with flags } \phi \text{ and alignment } \alpha} \qquad \frac{\mathtt{zero\_filled} \in \phi(s) \quad w \text{ is a write to } s \text{ other than } \mathrm{compiler.reserve}}{\text{ill-formed}}
  $$
  > **In Plain English:** A section is an always-comptime handle, like a level, so it never reaches runtime (`MEM-Escape`).
  > `compiler.emit`, `emit_bytes`, `emit_bits` and `reserve` append to the section they are given; there is no output without one.
  > A format makes its sections under its own names (`.text`, `.rdata`, `.tdata`, an address range) and assigns each of the six core roles (`object.code`, `object.read_only`, `object.data`, `object.zero`, `object.thread_local_data`, `object.thread_local_zero`) plus optional `object.read_only_relocated` (e.g., `.data.rel.ro` for relocated frozen read-only statics, falling back to `object.data` when omitted).
  > An architecture's encoders write only to the roles, which resolve to the format's sections because the four backend layers share one target namespace (`R-Merge`, `OS-Target`), so the same encoder serves every format.
  > Static storage is placed the same way: a writable slot comptime stored to goes in `object.data` with those contents, one never stored to in `object.zero`, an explicit `std.static.allocate_read_only` or `std.static.freeze_read_only` slot without relocations in `object.read_only`, and a frozen read-only slot with relocations in `object.read_only_relocated` (or `object.data` if the format omits that role) (`MEM-Static`, `MEM-String`).
  > Formats may query `compiler.sections.content_alignment(s)` to raise section and segment alignment (such as ELF `sh_addralign` and `PT_TLS` `p_align`) to cover over-aligned static slots.
  > A zero-filled section holds a size and no bytes: `reserve` grows it, and any other write is ill-formed, with a diagnostic that annotates the write and the section's `make` and a hint to use `reserve`.
  > Placement places the sections made before it runs; a section a writer makes is scratch space for a file it is building, never placed, and reaches disk only through `compiler.emit_artifact` (`O-Artifact`).
- **[O-Bits] Emission Is Bit-Granular:**  
  $$
  \frac{1 \le c \le \mathrm{size\_bits}(\mathtt{compiler.pointer\_sized}) \quad \beta = \text{the target's bit order}}{\mathrm{compiler.emit\_bits}(s, v, c) \rightsquigarrow \text{appends bits } v_{c-1} \dots v_0 \text{ (most significant first) or } v_0 \dots v_{c-1} \text{ (least significant first) at } s\text{'s cursor, filling each byte from its most or least significant bit}}
  $$
  $$
  c = 0 \lor c > \mathrm{size\_bits}(\mathtt{compiler.pointer\_sized}) \implies \text{ill-formed}; \qquad \text{two calls of } \mathrm{compiler.assembler.bit\_order} \text{ under one target} \implies \text{ill-formed}
  $$
  > **In Plain English:** Instructions are made of fields narrower than a byte: x86's ModRM is `mod:2 reg:3 rm:3`, its REX prefix `0100 W R X B`, and ARM and RISC-V pack registers and immediates into a 32-bit word.
  > `emit_bits` writes the low `count` bits of a word, so an encoder writes each field as it is drawn, with no shifting and masking of its own; `emit_bit` and `emit_nibble` are counts 1 and 4, and a machine that wants the names writes them as functions of its own.
  > `emit` is `emit_bits` of 8, and `emit_bytes` of 8 per byte, so there is one write path.
  > The order the bits fill a byte in is the machine's, declared once with `compiler.assembler.bit_order`: x86 reads naturally most significant first, writing `mod`, then `reg`, then `rm`; ARM and RISC-V least significant first, writing a word's fields from bit 0 upward, which lays the word out little-endian with no further work.
  > A machine that writes only whole bytes needs no declaration; one that writes a partial byte without it gets a diagnostic annotating the write, with a hint naming `bit_order`.
  > A second declaration under one target is ill-formed, annotating both.
  > Positions, patches, relocations and the end of a function's contribution are at byte boundaries (`O-Fixup`), so a section is always whole bytes by the time anything reads it.
- **[O-Fixup] Positions, Patches and Relocations:**  
  $$
  \frac{\text{the cursor of } s \text{ is at a byte boundary} \quad 0 \le o \quad o + 1 \le \mathrm{compiler.position}(s)}{\mathrm{compiler.patch}(s, o, b) \rightsquigarrow \text{byte } o \text{ of the current contribution to } s \text{ becomes } b} \qquad \frac{\text{a call of position, patch or relocate on } s\text{, or the end of a contribution, with } s\text{'s cursor inside a byte}}{\text{ill-formed}}
  $$
  $$
  \mathrm{compiler.relocate}(s, o, t, k, a) \rightsquigarrow \text{at placement, the bytes at } o \text{ hold } \mathrm{address}(t) + a \text{ encoded as } k\text{; resolved by the compiler if } t \text{ is defined in the object, else left to the writer}
  $$
  > **In Plain English:** A **contribution** is what one emission unit writes to one section: a function's body, the program's static data, or a writer's file.
  > `position` is the offset of the cursor within the current contribution, and `patch` overwrites a byte already in it, which is how a backend resolves a forward jump to a label (`B-Label`): emit a placeholder, remember its position, and patch it when the label is placed.
  > Patching outside the contribution is ill-formed, since another function's bytes are another query's value; the diagnostic annotates the patch and gives the contribution's size.
  > An address that is not known until placement is a relocation: `relocate` records that the bytes at `offset` must hold `target`'s address plus `addend`, where `target` is a function, a static or a library prototype (`FP-Load`).
  > Kinds `0..5` are the portable built-in kinds (`absolute_64`, `absolute_32`, `pc_relative_32`, `thread_local_offset_32`, `thread_local_indirect_offset_32`, `got_pc_relative_32`), `6..63` are reserved, and **kinds `>= 64` are target-defined** so new ISAs (such as ARM64 `ADRP`/`CALL26` or RISC-V `PCREL_HI20`) never require editing the core compiler binary.
  > Placement (`place_sections` and `jit_load_memory`) resolves intra-object relocations of built-in kinds directly, and for intra-object relocations of kind `>= 64` invokes the architecture's optional `compiler_impl.apply_relocation(section, offset, kind, target_addr, place_addr, addend) -> resolved: bit` hook; any import, relocatable-object relocation, or kind `>= 64` where `apply_relocation` is absent or returns `0` goes to `compiler.relocations.*` for the format writer to encode (an ELF `.rela.*` entry or Mach-O relocation).
  > A partial byte at any of these points is reported at the call that left it, with the number of bits still missing.
- **[O-Artifact] Sections Become Files:**  
  $$
  \frac{e \vdash s \Downarrow \sigma \quad e \vdash p \Downarrow \pi \quad \pi \text{ is a relative path with no } \mathtt{..} \text{ component} \quad \text{the cursor of } \sigma \text{ is at a byte boundary}}{\mathrm{compiler.emit\_artifact}(s, p) \rightsquigarrow \text{once the build succeeds, the file } \pi \text{ under the output directory holds the bytes of } \sigma \text{ as they are then}}
  $$
  $$
  \text{two calls with one } \pi \text{ in one build} \lor \pi \text{ absolute} \lor \pi \text{ has a } \mathtt{..} \text{ component} \implies \text{ill-formed}
  $$
  > **In Plain English:** There is no built-in output file.
  > Any section can be written out, under a path of the caller's choosing, as many times as there are files: a native backend writes one executable, a C backend a `.c` and a `.h`, a shader target its module beside a host binary.
  > The path is relative to the build's output directory, which the command line names, and may not leave it, so a build never writes outside the place it was told to.
  > Each path is written once in a build; the diagnostic for a second annotates both calls, with a hint to name one of them differently.
  > The file holds the section as it is when the build ends, a placed section's placed bytes, or a writer's scratch section once it has finished filling it, so a call may come before the last write.
  > Nothing is written by a build that fails, so a failed build never leaves half its files behind.
  > With no backend at all, comptime can still make a section, emit into it, and write it out directly.
  > Under a bundled target the file is not written but kept as a thin artifact of its slice, for the bundle's writer to read (`O-Bundle`).
- **[O-Format] The Format Writes the Files:**  
  $$
  \text{output}(\tau) = \text{the files } \tau\text{'s } \mathtt{compiler\_impl.write\_object}() \text{ emits (O-Artifact), run over } \mathrm{place\_sections}(\tau) \qquad \text{an import} \land \mathtt{object.dynamic\_imports} = 0 \implies \text{ill-formed}
  $$
  > **In Plain English:** Each function's bytes per section, with its patches and relocations, are the value of its own query (`emit_function`), so an edit re-emits only the functions it changes.
  > `place_sections` then joins the contributions of each section in declaration order, aligns them, gives every section an address (its own, if the format fixed one with `compiler.sections.set_address`), and resolves the relocations it can.
  > Last, the compiler calls the format's `compiler_impl.write_object`, a DOIR function whose arguments are all comptime, so it runs in the compiler and is never emitted (`C-Call`).
  > It reads the placed object through the floor's `compiler.sections`, `compiler.symbols`, `compiler.relocations`, and `compiler.attributes` (`H-Boot`, `AT-Query`, `AT-Core`), since Level-1 formats cannot name `std` (`L-Mono`).
  > It builds each file in a scratch section of its own, the headers emitted and the placed sections appended with `compiler.sections.copy`, which needs no loop over their bytes, and writes it with `compiler.emit_artifact`; a format with no header, such as flat, writes its placed section directly.
  > The format names no architecture, ABI, or operating system, and none names it.
  > What it needs from them, such as ELF's `e_machine`, `EI_OSABI` and interpreter path, and the path of each file, is a name the format reads but does not declare, which the target namespace defines beside the four pastes, so a missing one fails where it is used (`A-Res`).
  > A pairing the format cannot write is a diagnostic, not a new rule: a format with `object.dynamic_imports` of 0 (flat, hex) cannot hold a symbol imported from a library, so an object with one is ill-formed, and the diagnostic annotates the `load_from_library` that made the import and the format's `dynamic_imports`, with a hint to choose a format that links dynamically.
- **[O-Bundle] Alternative Targets Share One File:**  
  $$
  \frac{e \vdash f \Downarrow F \quad e \vdash t_i \Downarrow \tau_i \quad \tau_i \text{ are targets (L-Lower)}}{\langle \_ : \mathtt{compiler.level} = \mathrm{compiler.levels.bundle}(f, t_1, \dots, t_k) \rangle \rightsquigarrow \text{each } \tau_i \text{ is a host whose files are thin artifacts, and the build's files are those } F\text{'s } \mathtt{compiler\_impl.write\_bundle}() \text{ emits over them}}
  $$
  $$
  \text{a target in two bundles} \lor \text{two bundles in one build} \lor k < 2 \implies \text{ill-formed}
  $$
  > **In Plain English:** A macOS universal binary holds a complete x86_64 Mach-O and a complete arm64 one, and the system runs whichever matches the machine.
  > Two targets, x86_64 with macOS and Mach-O and arm64 with the same, already give two thin artifacts (`T-Value`, `T-Split`); what a bundle adds is saying that they are alternatives.
  > The targets of an ordinary multi-target build cooperate: one is the host, and the others are reached through bridges (`T-Bridge`).
  > The slices of a bundle do not: each is the host of its own slice (`L-Entry`), so the build needs no `set_host`, and a call from one slice to code live only on another is ill-formed (`T-Bridge`).
  > `bundle` is read by the scan, like `lower_to` (`L-Scan`), and `from` is a level that lowers onto no target, made from a namespace holding the writer.
  > A slice's writer runs as it would alone, but what it passes to `compiler.emit_artifact` is kept as a thin artifact instead of written (`O-Artifact`), so a slice's path never collides with another's.
  > The bundle's `compiler_impl.write_bundle` reads the thin artifacts through `compiler.artifacts`, slice by slice in the order the bundle names them, with each one's slice and path, builds the file in a scratch section and writes it with `compiler.emit_artifact`.
  > It names no target: a universal writer takes each slice's `cputype` and `cpusubtype` from bytes 4 to 11 of the slice's own Mach-O header, and its alignment from the `cputype` (2^14 for arm64, 2^12 for x86_64), then writes `fat_header`, one `fat_arch` per slice and the slices.
  > The same mechanism serves any container of several thin images; an image that holds code for two architectures inside it, such as an ELF with a GPU binary embedded, is one target bridging to another instead.
- **[O-Build] Top-Level DOIR Build Scripts:**  
  $$
  \mathrm{compiler.build}.\{\mathtt{executable}, \mathtt{native\_library}, \mathtt{object\_file}, \mathtt{module}\}(\text{source}, [\text{target}], \text{output\_path})
  $$
  > **In Plain English:** Every build is described in DOIR rather than by an external build system or a sprawling CLI flag surface.
  > A single `build.doir` file may call `compiler.build.*` any number of times — passing either a file path or `compiler.levels.this_file()` / a namespace — to produce executables (PIE), shared libraries (`.so`/`.dylib`), relocatable objects (`.o`), and `.bin.doir` library modules in one invocation, sharing the compiler's module cache and prelude.
  > Running `doir hello.doir` on a plain program file is equivalent to executing a minimal default build script calling `compiler.build.executable` for the host target.
  > A build script that emits artifacts without running its own root as an executable needs no root terminator (`WF-Term`).
- **[O-Visibility] `export`-Driven Native Symbol Visibility:**  
  $$
  \text{root } \text{Export} \in \text{Flags}(s) \implies \text{STB\_GLOBAL} + \text{STV\_DEFAULT}; \qquad \text{otherwise} \implies \text{STB\_LOCAL} \text{ (omitted from } \mathtt{.dynsym}\text{)}
  $$
  > **In Plain English:** Because DOIR compiles a library's `std.import` graph together as one build, the existing `export` keyword (`Flags.Export`, exposed to formats via `compiler.symbols.is_exported(sym)`) directly governs native symbol visibility for ~99% of declarations:
  > - Non-`export` declarations (and `export` declarations on internal imported modules not re-exported by the build root) emit as local/internal symbols (`STB_LOCAL`, never exposed in `.dynsym` and called PC-relative without PLT overhead).
  > - Root `export` declarations emit as public global symbols (`STB_GLOBAL`, `STV_DEFAULT`) in `.o` and `.so` outputs.
  > - Lightweight optional comptime modifiers beside `set_symbol_name` (`std.symbols.set_weak`, `set_visibility`, `set_symbol_version`, `set_section` taking a typed `compiler.section` handle, plus `set_section_group`, `set_initialization_priority`, and `set_exception_personality` over `compiler.attributes.core.linker_metadata` / `exception_personality`) cover the system-linker concepts `export` cannot express (`STB_WEAK`, mixed-C `.o` `hidden`/`protected` visibility, ELF symbol versions `@GLIBC_*`, custom output sections, COMDAT groups, `.init_array`/`.fini_array`, and `.eh_frame` personality pointers).
- **[O-Linker] Format-Owned Linker Sections, Debug & Unwind Tables:**  
  $$
  \text{formats query ECRS (AT-Query, AT-Core) and emit } \mathtt{.init\_array}/\mathtt{.fini\_array},\ \mathtt{.text.*}/\text{COMDAT},\ \mathtt{.eh\_frame},\ \text{DWARF, and custom section layouts via } \mathtt{compiler.sections}
  $$
  > **In Plain English:** Advanced linker features, unwind tables, and debug containers are written in DOIR format files rather than hardcoded in the core compiler:
  > - Format writers read `Location`, `CodeSpan`, `PhysicalRegister`, `Flags`, and user/library attributes (such as function initializer/finalizer tags, weak/COMDAT group tags, or `.eh_frame` CIE personality pointers) directly from ECRS.
  > - Section splitting (per-function `.text.<sym>` / `.data.<sym>` + `SHT_GROUP` COMDAT for `--gc-sections`), `.init_array`/`.fini_array`, custom freestanding memory maps (`compiler.sections.set_address`), `.eh_frame`, and DWARF all compose through `compiler.sections` and `compiler.emit_artifact`.

---

# Part III: Divergences

Implementation behavior that deliberately contradicts this specification is recorded here, with the rule tag it breaks and the reason.
Anything not listed is a bug in the implementation.
The entries below describe the legacy compiler (`tree/D`) and temporary `query-prototype` gaps tracked in [`roadmap.md`](roadmap.md); they are not licence to keep them permanently.

| Rule | Divergence | Reason |
| ---- | ---------- | ------ |
| [AT-Set] | Legacy `tree/D`: `std.attributes.mark` stores a fresh opaque marker and offers no way to store a chosen entity. | Hook attributes must name a function, so attributes were redesigned as types (`AT-Type`, `AT-Set`). |

### Core profile

Shortcuts a core-profile implementation (`P-Core`) takes are recorded here against the rule they break.

| Rule | Divergence | Reason |
| ---- | ---------- | ------ |
| [P-Core] | The core's check driver (`core/bin/doir-core`) parses `reference/compiler.doir` as the builtin block and `standard.doir` from source as a prelude to each case, with the host machine as DOIR text the core supplies (`doir.core.machine`). | Zero-embedded-source design keeps the prelude external on disk, in memory, or via `.bin.doir` snapshots (`roadmap.md` Phase 13). |
