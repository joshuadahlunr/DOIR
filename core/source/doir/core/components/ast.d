/// The binding components of `doir.spec.md` Part II §1 that the parser writes through `doir.core.builders`, and the `Lookup*` components it writes in place of the names it does not resolve.
/// Every one holding an entity id mixes in `ecrs.relation.Relates` (`E-Remap`).
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable typeEntity = ecrs.context.addEntity(store), entity = ecrs.context.addEntity(store);
/// ecrs.context.addComponent!TypeOf(store, entity).type = typeEntity;
/// assert(ecrs.context.getComponent!TypeOf(store, entity).type == typeEntity);
/// ---
module doir.core.components.ast;

static import doir.core.strings;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;
static import fp.dynarray;
static import fp.lifecycle;

@nogc nothrow:


// --- bindings ----------------------------------------------------------------

/// The interned declaration name; absent for `_` declarations.
struct Name {
	doir.core.strings.StringId value; /// The interned identifier.
}

/// The enclosing entity: the block that lists this declaration, the function type that lists this parameter (`R-Param`), or the declaration whose type is this function type written in place (`WF-Par`).
struct Parent {
	mixin ecrs.relation.Relates!"parent";
}

/// The ordered child declarations of a block, function body, aggregate type or namespace.
struct Block {
	mixin ecrs.relation.Relates;
}

/// The type binding of a value; `type` for a type entity.
struct TypeOf {
	mixin ecrs.relation.Relates!"type";
}

/// The layout ⟨size, align, unique⟩ in bits.
/// The parser writes it zeroed on an aggregate or function type; layout queries fill in size and alignment.
struct TypeDefinition {
	size_t size = 0; /// Size in bits.
	size_t alignment = 0; /// Alignment in bits.
	size_t unique = ReservedUnique.structural; /// Structural or distinct type discriminator.
}

/// The discriminators the builtin types reserve, so `S-Struct` keeps them apart from every structural type of the same layout (`M-Distinct`, `S-Numeric`, `FP-Type`).
/// `std.types.distinct_copy` and `compiler.comptime_base_type` hand out fresh ones from `firstFresh` up.
enum ReservedUnique : size_t {
	structural = 0, /// Every type the program defines without `std.types.distinct_copy`.
	type = 1, /// `type`.
	deducedType = 2, /// `deduced type`, a type distinct from `type` (Part I §7).
	block = 3, /// `block`.
	pack = 4, /// `pack`, a variadic parameter's type (`F-Pack`).
	signed = 5, /// Every `compiler.signed_base_type` (`S-Numeric`).
	float_ = 6, /// Every `compiler.float_base_type` (`S-Numeric`).
	functionPointer = 7, /// Every `std.types.function_pointer` (`FP-Type`).
	bfloat = 8, /// Every `compiler.bfloat_base_type` (`S-Numeric`, `N-Float`).
	extendedFloat = 9, /// Every `compiler.extended_float_base_type` (`S-Numeric`, `N-Float`, `T-Optional`).
	error = 10, /// `compiler.error_type`, the poison error sentinel (`S-Error`).
	firstFresh = 11, /// The first discriminator a fresh type may take.
}

/// Makes this entity another name for a binding (`A-Res`).
/// Written by resolution or by evaluation (`A-Bind`), never by the parser.
struct Alias {
	mixin ecrs.relation.Relates!"target";
}

/// The parameter bindings of a function type (`R-Param`), or the argument bindings of a call (`WF-Arg`).
struct FunctionInputs {
	mixin ecrs.relation.Relates;
}

/// The return type binding of a function type; absent means `void`.
/// Copied onto the functions declared with it.
struct FunctionReturn {
	mixin ecrs.relation.Relates!"type";
}

/// The callee binding of a call.
struct Call {
	mixin ecrs.relation.Relates!"callee";
}

/// A literal's payload (`V-Literal`): an integer or character code point, a float, or a byte string.
/// Integers up to 64 bits (or negative down to `-2^63`) live inline in `integerValue`; wider 128-bit integers intern their 16-byte little-endian payload in `bytesValue`.
struct ConstantVal {
	/// Which payload the literal has.
	enum Kind : ubyte { integer, float_, bytes, negativeInteger, wideInteger, wideNegativeInteger }

	Kind kind = Kind.integer; /// Which of the fields below is meaningful.
	doir.core.strings.StringId rawText = doir.core.strings.unnamed; /// Optional interned float literal spelling for exact 80-bit extended rounding (`V-Literal`).
	union {
		ulong integerValue = 0; /// An integer literal's bit pattern, a negative integer's two's-complement bit pattern, or a character literal's code point.
		double floatValue; /// A float literal, rounded to its declared type later (`V-Literal`).
		doir.core.strings.StringId bytesValue; /// A string literal's bytes after escapes, or a 16-byte little-endian 128-bit integer payload, interned.
	}
}

/// An integer or character literal.
///
/// Params:
///   value = The integer value or character code point.
///
/// Returns: A `ConstantVal` of kind `Kind.integer`.
///
/// Examples:
/// ---
/// assert(integerConstant(0xFF).integerValue == 255);
/// ---
ConstantVal integerConstant(ulong value) {
	ConstantVal result;
	result.kind = ConstantVal.Kind.integer;
	result.integerValue = value;
	return result;
}

/// The negative integer `-magnitude`, its bit pattern stored as two's complement.
///
/// Params:
///   magnitude = The positive magnitude to negate.
///
/// Returns: A `ConstantVal` of kind `Kind.negativeInteger`.
///
/// Examples:
/// ---
/// assert(negativeIntegerConstant(5).kind == ConstantVal.Kind.negativeInteger);
/// assert(negativeIntegerConstant(5).integerValue == ulong.max - 4);
/// ---
ConstantVal negativeIntegerConstant(ulong magnitude) {
	ConstantVal result;
	result.kind = ConstantVal.Kind.negativeInteger;
	result.integerValue = 0 - magnitude;
	return result;
}

/// A float literal.
///
/// Params:
///   value = The floating-point value.
///   rawText = Optional interned spelling for exact 80-bit extended rounding.
///
/// Returns: A `ConstantVal` of kind `Kind.float_`.
///
/// Examples:
/// ---
/// assert(floatConstant(0.5).kind == ConstantVal.Kind.float_);
/// ---
ConstantVal floatConstant(double value, doir.core.strings.StringId rawText = doir.core.strings.unnamed) {
	ConstantVal result;
	result.kind = ConstantVal.Kind.float_;
	result.rawText = rawText;
	result.floatValue = value;
	return result;
}

/// A wide (65..128-bit) non-negative integer literal whose 16-byte little-endian value is interned in `bytes`.
///
/// Params:
///   bytes = Interned 16-byte little-endian integer payload.
///
/// Returns: A `ConstantVal` of kind `Kind.wideInteger`.
///
/// Examples:
/// ---
/// static import doir.core.strings;
/// assert(wideIntegerConstant(doir.core.strings.StringId(5)).kind == ConstantVal.Kind.wideInteger);
/// ---
ConstantVal wideIntegerConstant(doir.core.strings.StringId bytes) {
	ConstantVal result;
	result.kind = ConstantVal.Kind.wideInteger;
	result.bytesValue = bytes;
	return result;
}

/// A wide negative integer literal (`-2^127 .. -2^63 - 1`) whose 16-byte little-endian two's-complement value is interned in `bytes`.
///
/// Params:
///   bytes = Interned 16-byte little-endian two's-complement payload.
///
/// Returns: A `ConstantVal` of kind `Kind.wideNegativeInteger`.
///
/// Examples:
/// ---
/// static import doir.core.strings;
/// assert(wideNegativeIntegerConstant(doir.core.strings.StringId(6)).kind == ConstantVal.Kind.wideNegativeInteger);
/// ---
ConstantVal wideNegativeIntegerConstant(doir.core.strings.StringId bytes) {
	ConstantVal result;
	result.kind = ConstantVal.Kind.wideNegativeInteger;
	result.bytesValue = bytes;
	return result;
}

/// A string literal, its bytes already interned.
///
/// Params:
///   value = The interned byte string identifier.
///
/// Returns: A `ConstantVal` of kind `Kind.bytes`.
///
/// Examples:
/// ---
/// static import doir.core.strings;
/// assert(bytesConstant(doir.core.strings.StringId(3)).bytesValue == doir.core.strings.StringId(3));
/// ---
ConstantVal bytesConstant(doir.core.strings.StringId value) {
	ConstantVal result;
	result.kind = ConstantVal.Kind.bytes;
	result.bytesValue = value;
	return result;
}

/// The flag set of Part II §1 (`AT-Core` ID 2, `compiler.attributes.flag_bits`).
/// The parser writes `Valueless`, `Namespace`, `Export`, `Comptime` on literals (`C-Constant`) and the call prefixes; every other flag is a comptime effect, positioned by `C-Order`.
struct Flags {
	/// Flag bit constants matching `compiler.attributes.flag_bits` 1-to-1 (Part II §1, `AT-Core`).
	enum : ulong {
		None = 0, /// No flags set.
		Valueless = 1UL << 0, /// Declaration has no value (`x : T`).
		Namespace = 1UL << 1, /// Namespace block.
		Export = 1UL << 2, /// Exported symbol.
		Comptime = 1UL << 3, /// Evaluated at compile time.
		AlwaysComptime = 1UL << 4, /// Must always be evaluated at compile time.
		NeverComptime = 1UL << 5, /// Must never be evaluated at compile time.
		Union = 1UL << 6, /// Aggregate fields overlap as a union.
		Packed = 1UL << 7, /// Aggregate has no padding between fields.
		Signed = 1UL << 8, /// Signed integer base type.
		Float = 1UL << 9, /// Floating-point base type.
		BFloat = 1UL << 10, /// Brain floating-point base type (`bf16`).
		ReadOnly = 1UL << 11, /// Read-only binding.
		Inline = 1UL << 12, /// Request inlining.
		NeverInline = 1UL << 13, /// Forbid inlining.
		Flatten = 1UL << 14, /// Flatten aggregate fields.
		Tail = 1UL << 15, /// Tail call.
		Terminator = 1UL << 16, /// Call through this function type terminates its enclosing block (`WF-Term`).
		Pure = 1UL << 17, /// Function has no side effects.
		Integer = 1UL << 18, /// Machine integer base type (`S-Numeric`).
		Vector = 1UL << 19, /// Fixed-width SIMD vector type (`SIMD-Vector`).
		ThreadLocal = 1UL << 20, /// External thread-local global symbol (`MEM-TLS`, `I-Extern`).
		RuntimeVariadic = 1UL << 21, /// Runtime C-ABI variadic function type whose final parameter is `pack` (`F-Pack`).
		ExtendedFloat = 1UL << 22, /// 80-bit IEEE extended floating-point base type (`f80`, x87 `long double`).
		Complex = 1UL << 23, /// Complex floating-point pair aggregate (`_Complex float`/`double`/`long double`, SysV `COMPLEX_X87`).
		CxxUserCtor = 1UL << 24, /// Aggregate with a user-provided C++ constructor.
		CxxNonTrivial = 1UL << 25, /// Aggregate non-trivial for C++ calls (Itanium hidden `sret` + invisible-ref parameter passing).
		NoUnwind = 1UL << 26, /// Function guaranteed not to unwind/throw (`std.symbols.mark_no_unwind`).
		CxxMemberFunction = 1UL << 27, /// C++ non-static member function.
		Internal = 1UL << 28, /// Declaration marked `internal`, stopping `I-ExportNS` propagation.
		Naked = 1UL << 29, /// Function emits no compiler-generated prologue, epilogue, or callee-saved saves (`std.functions.mark_naked`).
		NoRedZone = 1UL << 30, /// Function must never touch stack storage below the active stack pointer (`std.functions.mark_no_red_zone`).
		AbiLowered = 1UL << 31, /// Lowered function root has completed target ABI lowering (`lower_abi`).
		MoveOnly = 1UL << 32, /// Non-copyable linear/move-only type (`std.types.move_only`, `V-Move`).
		TaggedUnion = 1UL << 33, /// Tagged-union `{ tag, payload }` aggregate whose active variant follows `tag` (`std.types.tagged_union`).
	}

	ulong flags = None; /// The set, one bit per flag.
}

/// The two-word type `deduced type`, as a parameter's `LookupTypeOf` spells it: no declaration can shadow a name with a space in it, so resolution maps it straight to the builtin `deduced_type` (`D-Deduce`).
enum deducedTypeName = "deduced type";


// --- lookups -----------------------------------------------------------------

/// An unresolved type: the interned path written in type position, stood in for by `TypeOf` once resolved.
struct LookupTypeOf {
	doir.core.strings.StringId name; /// Interned type path.
}

/// An unresolved return type of a function type, stood in for by `FunctionReturn`.
struct LookupFunctionReturn {
	doir.core.strings.StringId name; /// Interned return type path.
}

/// An unresolved callee, stood in for by `Call`.
struct LookupCall {
	doir.core.strings.StringId name; /// Interned callee path.
}

/// The unresolved arguments of a call, every one a name (`WF-Arg`), stood in for by `FunctionInputs`.
struct LookupFunctionInputs {
	fp.dynarray.DynamicArray!(doir.core.strings.StringId) names; /// The argument names, in order; an owned fp dynarray, compared and hashed by its contents.

	/// Encodes `self.names` into `out_` for `ecrs.serialization`.
	///
	/// Params:
	///   self = Lookup inputs component to encode.
	///   out_ = Output byte buffer.
	///
	/// Returns: True on success, or false on allocation refusal.
	///
	/// Examples:
	/// ---
	/// static import doir.core.strings;
	/// static import fp.dynarray;
	/// LookupFunctionInputs inputs, decoded;
	/// scope(exit) fp.dynarray.free(inputs.names);
	/// scope(exit) fp.dynarray.free(decoded.names);
	/// assert(fp.dynarray.pushBack(inputs.names, doir.core.strings.StringId(3)));
	/// fp.dynarray.DynamicArray!ubyte bytes;
	/// scope(exit) fp.dynarray.free(bytes);
	/// assert(LookupFunctionInputs.serialize(inputs, bytes));
	/// const(ubyte)[] raw = fp.dynarray.slice(bytes);
	/// assert(LookupFunctionInputs.deserialize(decoded, raw));
	/// assert(raw.length == 0);
	/// assert(decoded.names[0] == doir.core.strings.StringId(3));
	/// ---
	static bool serialize(const ref LookupFunctionInputs self, ref fp.dynarray.DynamicArray!ubyte out_) @trusted @nogc nothrow {
		auto items = fp.dynarray.slice(self.names);
		immutable ulong count = items.length;
		if (!fp.dynarray.concatenate(out_, (cast(const(ubyte)*) &count)[0 .. count.sizeof])) return false;
		if (count == 0) return true;
		return fp.dynarray.concatenate(out_, (cast(const(ubyte)*) items.ptr)[0 .. cast(size_t) count * doir.core.strings.StringId.sizeof]);
	}

	/// Decodes `self.names` from `data`, advancing `data` past the consumed bytes.
	///
	/// Params:
	///   self = Empty lookup inputs component to populate.
	///   data = Input byte slice advanced past the decoded bytes.
	///
	/// Returns: True on success, or false if `data` is malformed or allocation fails.
	///
	/// Examples:
	/// ---
	/// LookupFunctionInputs decoded;
	/// static immutable ubyte[2] truncated = [1, 0];
	/// const(ubyte)[] data = truncated[];
	/// assert(!LookupFunctionInputs.deserialize(decoded, data));
	/// assert(decoded.names.isNull);
	/// ---
	static bool deserialize(ref LookupFunctionInputs self, ref const(ubyte)[] data) @trusted @nogc nothrow {
		ulong count;
		if (data.length < count.sizeof) return false;
		fp.lifecycle.copy((cast(ubyte*) &count)[0 .. count.sizeof], data[0 .. count.sizeof]);
		auto rest = data[count.sizeof .. $];
		if (count > rest.length / doir.core.strings.StringId.sizeof) return false;
		immutable bytes = cast(size_t) count * doir.core.strings.StringId.sizeof;
		if (count > 0) {
			if (fp.dynarray.growToSize(self.names, cast(size_t) count) is null) return false;
			fp.lifecycle.copy((cast(ubyte*) self.names.ptr)[0 .. bytes], rest[0 .. bytes]);
		}
		data = rest[bytes .. $];
		return true;
	}
}

/// The target of `x : alias = y`, stood in for by `Alias` (`A-Res`).
struct LookupAlias {
	doir.core.strings.StringId name; /// Interned alias target path.
}

/// A declaration's value or a parameter's default written as a bare name (`x : T = y`), which evaluation binds as an alias or a copy (`A-Bind`).
struct LookupValue {
	doir.core.strings.StringId name; /// Interned value target path.
}

/// An embedded foreign-language block `language "name" { body }` awaiting frontend expansion (`I-Language`).
struct LanguageBlock {
	doir.core.strings.StringId languageName = doir.core.strings.unnamed; /// Interned frontend language name.
	doir.core.strings.StringId bodyText = doir.core.strings.unnamed; /// Interned UTF-8 text strictly inside `{ ... }`.
	uint bodyStartByte = 0; /// Absolute byte offset in source right after the opening `{`.
	uint bodyEndByte = 0; /// Absolute byte offset in source of the closing `}`.
}

@system unittest { // libECRS silently skips a holder whose hook is not `@nogc nothrow`; every holder of an entity id must pass (E-Remap)
	static assert(ecrs.registry.hasRemapEntities!Parent, "Parent must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!Block, "Block must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!TypeOf, "TypeOf must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!Alias, "Alias must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!FunctionInputs, "FunctionInputs must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!FunctionReturn, "FunctionReturn must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!Call, "Call must have remapEntities");
	static assert(ecrs.registry.hasSerialize!LookupFunctionInputs, "LookupFunctionInputs must have serialize hooks");
}

version(unittest) static import doir.core.testing;

@system unittest { // literal payloads, and unresolved arguments hashed by content and released with their component
	assert(integerConstant(7).kind == ConstantVal.Kind.integer, "integerConstant kind");
	assert(integerConstant(7).integerValue == 7, "integerConstant value");
	assert(negativeIntegerConstant(7).kind == ConstantVal.Kind.negativeInteger, "negativeIntegerConstant kind");
	assert(negativeIntegerConstant(7).integerValue == ulong.max - 6, "negativeIntegerConstant value");
	assert(floatConstant(0.5).kind == ConstantVal.Kind.float_, "floatConstant kind");
	assert(floatConstant(0.5).floatValue == 0.5, "floatConstant value");
	assert(bytesConstant(doir.core.strings.StringId(3)).kind == ConstantVal.Kind.bytes, "bytesConstant kind");
	assert(bytesConstant(doir.core.strings.StringId(3)).bytesValue == doir.core.strings.StringId(3), "bytesConstant value");

	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	immutable first = doir.core.testing.addEntity(store), second = doir.core.testing.addEntity(store);
	assert(ecrs.context.addComponent!LookupFunctionInputs(store, first) !is null, "add first LookupFunctionInputs");
	assert(ecrs.context.addComponent!LookupFunctionInputs(store, second) !is null, "add second LookupFunctionInputs");
	auto firstInputs = &ecrs.context.getForWriting!LookupFunctionInputs(store, first);
	auto secondInputs = &ecrs.context.getForWriting!LookupFunctionInputs(store, second);
	assert(fp.dynarray.pushBack(firstInputs.names, doir.core.strings.StringId(1)), "push first name");
	assert(fp.dynarray.pushBack(secondInputs.names, doir.core.strings.StringId(1)), "push second name");
	assert(firstInputs.names.ptr !is secondInputs.names.ptr, "distinct backing buffers");
	assert(fp.lifecycle.contentHash(*firstInputs) == fp.lifecycle.contentHash(*secondInputs), "equal inputs hash equal");
	assert(fp.lifecycle.equal(*firstInputs, *secondInputs), "equal inputs compare equal");
	assert(fp.dynarray.pushBack(secondInputs.names, doir.core.strings.StringId(2)), "push extra name");
	assert(fp.lifecycle.contentHash(*firstInputs) != fp.lifecycle.contentHash(*secondInputs), "different inputs hash different");
	assert(!fp.lifecycle.equal(*firstInputs, *secondInputs), "different inputs compare different");
	assert(ecrs.context.removeComponent!LookupFunctionInputs(store, first), "remove LookupFunctionInputs");
	assert(!ecrs.context.hasComponent!LookupFunctionInputs(store, first), "removed LookupFunctionInputs absent");
}
