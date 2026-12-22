/// The pretty printer: a parsed block written back out as DOIR source, one declaration per line, laid out by `doir.format` as the language server formats a file.
/// It inverts `doir.core.syntax.parser`'s build, so the text parses back into an equivalent store: the same declarations, names, types, values, flags and source annotations (`AT-Source`).
/// Comments, `language` blocks (`I-Language`) and literal spellings are not kept: a character or hexadecimal literal prints as its decimal value, a raw string as an escaped one, and a float as the shortest decimal that reads back to the same `double`.
/// No literal is a NaN or reads back as positive infinity's own spelling, so a declaration's NaN or positive infinity prints as the `N-Limits` call on its written type, `std.numbers.not_a_number(T)` or `std.numbers.infinity(T)`, which reads back as that call rather than as a constant.
/// A parameter default cannot be a call, so an infinite one prints as the literal `1e999` and a NaN one as the call, which does not parse.
///
/// It reads the components the parser writes, the `Lookup*` names among them, so it prints a store before name resolution.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import fp.string;
/// static import doir.query;
/// static import doir.source;
/// static import doir.core.strings;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// immutable file = doir.source.addFile(engine, strings, "a.doir");
/// assert(doir.source.commit(engine, strings, file, "x:std.u8=0x5 // five") == 0);
/// auto text = print(store, strings, doir.source.rootOf(engine, file)).get;
/// scope(exit) fp.string.free(text);
/// assert(fp.string.slice(text) == "x : std.u8 = 5\n");
/// ---
module doir.printer;

static import doir.core.components.ast;
static import doir.core.components.effects;
static import doir.core.components.lowering;
static import doir.core.components.semantics;
static import doir.core.components.source;
static import doir.core.components.types;
static import doir.core.emission;
static import doir.core.modules;
static import doir.core.strings;
static import doir.core.syntax.lexer;
static import doir.core.syntax.parser;
static import doir.core.syntax.tables;
static import doir.core.types;
static import doir.core.wide_numbers;
static import doir.engine.locations;
static import doir.format;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;
static import fp.string.ascii;
static import fp.string.numbers;
static import fp.string.utf;
static import std.typecons;

version(unittest) static import fp.testing;

@nogc nothrow:


// --- spelling ----------------------------------------------------------------

// Whether all of `text` lexes as one token of `kind`: what the printer's spellings promise the parser.
private bool lexesAs(const(char)[] text, doir.core.syntax.lexer.TokenKind kind) {
	if (text.length == 0) return false;
	auto cursor = doir.core.syntax.lexer.Cursor(text);
	immutable target = doir.core.syntax.lexer.next(cursor);
	return target.kind == kind && target.length == text.length;
}

// Whether `escaped` decodes back to exactly `text`, or the check itself could not allocate.
private bool decodesTo(const(char)[] escaped, const(char)[] text) {
	fp.string.String decoded;
	scope(exit) fp.string.free(decoded);
	immutable result = doir.core.syntax.parser.decodeString(escaped, &decoded);
	return result.error is null && (result.refused || fp.string.slice(decoded) == text);
}

// Whether `name` lexes as a single plain `Identifier` (no `.`), so it needs no `%"..."`.
private bool isPlainIdentifier(const(char)[] name) {
	if (name.length == 0) return false;
	foreach (keyword; doir.core.syntax.tables.keywords) {
		if (name == keyword) return false;
	}
	size_t i = 0;
	immutable first = fp.string.utf.decode(name, i);
	if (!first.valid || (first.codepoint != '%' && !doir.core.syntax.lexer.isIdentifierStart(first.codepoint))) return false;
	while (i < name.length) {
		immutable character = fp.string.utf.decode(name, i);
		if (!character.valid || !doir.core.syntax.lexer.isIdentifierContinue(character.codepoint)) return false;
	}
	assert(lexesAs(name, doir.core.syntax.lexer.TokenKind.identifier), "a plain identifier the lexer does not read as one identifier");
	return true;
}

// Whether `name` is a plain `Path` (`Identifier ('.' Identifier)*`) whose every segment needs no `%"..."`.
private bool isPlain(const(char)[] name) {
	if (name.length == 0) return false;
	size_t start = 0;
	foreach (i, character; name) {
		if (character != '.') continue;
		if (!isPlainIdentifier(name[start .. i])) return false;
		start = i + 1;
	}
	return isPlainIdentifier(name[start .. $]);
}

// Appends `text` as `StringChar`s that decode back to exactly its bytes: well-formed printable UTF-8 as is, everything else escaped.
private bool appendEscaped(ref fp.string.String out_, const(char)[] text) {
	static immutable hex = "0123456789abcdef";
	bool afterByte = false; // a `\x` escape is greedy, so a hex digit after one is escaped too
	immutable begin = fp.string.size(out_);
	size_t i = 0;
	while (i < text.length) {
		immutable start = i;
		immutable decoded = fp.string.utf.decode(text, i);
		assert(i > start, "decoding did not advance within the text");
		assert(i <= text.length, "decoding did not advance within the text");
		if (!decoded.valid) { // `decode` consumed the one byte, which is escaped
			immutable second = cast(ubyte) text[start];
			if (!fp.string.append(out_, "\\x", hex[second >> 4 .. (second >> 4) + 1], hex[second & 15 .. (second & 15) + 1])) return false;
			afterByte = true;
			continue;
		}
		immutable character = decoded.codepoint;
		const(char)[] named = null;
		switch (character) {
			case '"':
				named = `\"`;
				break;
			case '\\':
				named = `\\`;
				break;
			case '\n':
				named = `\n`;
				break;
			case '\t':
				named = `\t`;
				break;
			case '\r':
				named = `\r`;
				break;
			case '\a':
				named = `\a`;
				break;
			case '\b':
				named = `\b`;
				break;
			case '\f':
				named = `\f`;
				break;
			case '\v':
				named = `\v`;
				break;
			default: break;
		}
		bool ok;
		if (named !is null) ok = fp.string.concatenate(out_, named);
		else if (character < 0x20 || character == 0x7F || (afterByte && character < 0x80 && fp.string.ascii.isHexDigit(cast(char) character)))
			ok = fp.string.append(out_, "\\u00", hex[character >> 4 .. (character >> 4) + 1], hex[character & 15 .. (character & 15) + 1]);
		else ok = fp.string.concatenate(out_, text[start .. i]);
		if (!ok) return false;
		afterByte = false;
	}
	assert(decodesTo(fp.string.slice(out_)[begin .. $], text), "the escaped text decodes to other bytes");
	return true;
}

// Too large for any float type, so the literal rounds to infinity (spec: a float literal rounds to the nearest representable value).
private enum string infinityLiteral = "1e999";

// Appends `value`, not a NaN, as a `FloatConstant`: shortest decimal, a point added so it does not lex as an integer, `infinityLiteral` for infinity.
private bool appendFloat(ref fp.string.String out_, double value) {
	assert(value == value, "a NaN has no literal");
	if (value == double.infinity || value == -double.infinity) return fp.string.append(out_, value < 0 ? "-" : "", infinityLiteral);
	immutable start = fp.string.size(out_);
	if (!fp.string.numbers.appendFloat(out_, value)) return false;
	bool point = false;
	foreach (character; fp.string.slice(out_)[start .. $]) point = point || character == '.' || character == 'e';
	if (!point && !fp.string.concatenate(out_, ".0")) return false;
	assert(lexesAs(fp.string.slice(out_)[start .. $], doir.core.syntax.lexer.TokenKind.float_), "the spelling does not lex as a float");
	return true;
}


// --- printing ----------------------------------------------------------------

// The printer chooses tokens and where lines end; `doir.format` lays them out, so the two agree on spacing and indentation.
private enum size_t maxPrintDepth = 4096;

/// Whether `printHumanized` prints full hydrated bodies or only exported interface prototypes.
enum HumanizeView : ubyte {
	full, /// Emit all hydrated function bodies and definitions.
	interfaceOnly, /// Omit function bodies, emitting prototype declarations and types only.
}

private struct Printer {
	const(ecrs.context.Context)* store;
	const(doir.core.strings.Strings)* strings;
	fp.string.String out_;
	size_t depth;
	bool attached; // the next token follows the last with no space, as a call's `(` follows its callee
	bool humanize;
	bool interfaceOnly;
	bool debugMode;
	bool emitIr;
	size_t indent;
	const(doir.core.emission.PlacedObject)* placed;
}

// Starts a token: a space after the last one on its line, unless it is attached.
private bool space(ref Printer printer) {
	immutable count = fp.string.size(printer.out_);
	immutable separate = count && printer.out_[count - 1] != '\n' && printer.out_[count - 1] != '\t' && !printer.attached;
	printer.attached = false;
	return !separate || fp.string.append(printer.out_, ' ');
}

// Appends the tokens of `text`, separated by spaces.
private bool tokens(ref Printer printer, const(char)[] text) {
	return space(printer) && fp.string.concatenate(printer.out_, text);
}

// `quote` forces `%"..."` where the plain spelling would make the parser build another form, as `type` before a block does.
private bool appendName(ref Printer printer, doir.core.strings.StringId name, bool quote = false) {
	const text = doir.core.strings.text(*printer.strings, name);
	if (!space(printer)) return false;
	if (!quote && isPlain(text)) return fp.string.concatenate(printer.out_, text);
	return fp.string.concatenate(printer.out_, `%"`) && appendEscaped(printer.out_, text) && fp.string.concatenate(printer.out_, `"`);
}

// A declaration's or parameter's own name (`Identifier`, no bare `.`), where a bare `_` spells none.
private bool appendOwnName(ref Printer printer, ecrs.registry.EntityId entity) {
	auto name = ecrs.context.findComponent!(doir.core.components.ast.Name)(*printer.store, entity);
	if (name !is null) {
		const text = doir.core.strings.text(*printer.strings, name.value);
		return appendName(printer, name.value, text == "_" || !isPlainIdentifier(text));
	}
	if ((printer.debugMode || printer.emitIr) && (ecrs.context.hasComponent!(doir.core.components.lowering.LoweredFrom)(*printer.store, entity)
		|| ecrs.context.hasComponent!(doir.core.components.lowering.VirtualReg)(*printer.store, entity)))
		return space(printer) && fp.string.append(printer.out_, "%", entity);
	return tokens(printer, "_");
}

private bool isExtendedFloatTyped(ref const ecrs.context.Context store, ecrs.registry.EntityId typed) {
	const typeOf = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(store, typed);
	if (typeOf is null) return false;
	immutable target = doir.core.types.through(store, typeOf.type);
	if (const frozen = ecrs.context.findComponent!(doir.core.components.effects.FrozenFlags)(store, target))
		return (frozen.flags & doir.core.components.ast.Flags.ExtendedFloat) != 0;
	const raw = ecrs.context.findComponent!(doir.core.components.ast.Flags)(store, target);
	return raw !is null && (raw.flags & doir.core.components.ast.Flags.ExtendedFloat) != 0;
}

// The value of `typed`, a declaration or, if `parameter`, a parameter default, whose written type a NaN or an infinity's `N-Limits` call names.
private bool appendConstant(ref Printer printer, ecrs.registry.EntityId typed, bool parameter, ref const doir.core.components.ast.ConstantVal value) {
	if (!space(printer)) return false;
	final switch (value.kind) {
		case doir.core.components.ast.ConstantVal.Kind.integer:
			return fp.string.append(printer.out_, value.integerValue);
		case doir.core.components.ast.ConstantVal.Kind.negativeInteger:
			return fp.string.append(printer.out_, "-") && fp.string.append(printer.out_, 0 - value.integerValue);
		case doir.core.components.ast.ConstantVal.Kind.wideInteger:
			return appendWideIntegerHex(printer, value.bytesValue, false);
		case doir.core.components.ast.ConstantVal.Kind.wideNegativeInteger:
			return appendWideIntegerHex(printer, value.bytesValue, true);
		case doir.core.components.ast.ConstantVal.Kind.float_:
			immutable notANumber = value.floatValue != value.floatValue;
			if (!notANumber && value.rawText != doir.core.strings.unnamed && isExtendedFloatTyped(*printer.store, typed))
				return fp.string.concatenate(printer.out_, doir.core.strings.text(*printer.strings, value.rawText));
			if (!notANumber && (parameter || value.floatValue != double.infinity)) return appendFloat(printer.out_, value.floatValue);
			if (!fp.string.concatenate(printer.out_, notANumber ? "std.numbers.not_a_number" : "std.numbers.infinity")) return false;
			printer.attached = true;
			return tokens(printer, "(") && appendType(printer, typed, parameter) && tokens(printer, ")");
		case doir.core.components.ast.ConstantVal.Kind.bytes:
			return fp.string.concatenate(printer.out_, `"`) && appendEscaped(printer.out_, doir.core.strings.text(*printer.strings, value.bytesValue)) && fp.string.concatenate(printer.out_, `"`);
	}
}

private bool appendWideIntegerHex(ref Printer printer, doir.core.strings.StringId bytesId, bool negative) {
	ubyte[16] rawBytes = 0;
	if (!doir.core.wide_numbers.readWideBytes(*printer.strings, bytesId.value, rawBytes))
		return fp.string.concatenate(printer.out_, "0");
	auto magnitude = doir.core.wide_numbers.u128FromBytes(rawBytes);
	if (negative) magnitude = doir.core.wide_numbers.negU128(magnitude);
	if (negative && !fp.string.concatenate(printer.out_, "-")) return false;
	char[16] highHex;
	char[16] lowHex;
	formatHex64(magnitude.high, highHex);
	formatHex64(magnitude.low, lowHex);
	if (magnitude.high == 0) return fp.string.append(printer.out_, "0x", lowHex[]);
	size_t trim = 0;
	while (trim + 1 < highHex.length && highHex[trim] == '0') ++trim;
	return fp.string.append(printer.out_, "0x", highHex[trim .. $], lowHex[]);
}

// A parameter's `deduced type` is the interned `deducedTypeName`, which only a parameter may spell bare (`D-Deduce`).
private bool appendType(ref Printer printer, ecrs.registry.EntityId entity, bool parameter, bool quote = false) {
	if (auto lookup = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(*printer.store, entity)) {
		if (parameter && doir.core.strings.text(*printer.strings, lookup.name) == doir.core.components.ast.deducedTypeName) return tokens(printer, "deduced type");
		return appendName(printer, lookup.name, quote);
	}
	auto typeOf = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*printer.store, entity);
	if (typeOf is null && (printer.humanize || printer.debugMode || printer.emitIr)) return tokens(printer, "_");
	assert(typeOf !is null, "a typed declaration has neither LookupTypeOf nor an in-place TypeOf");
	if (isFunctionTypeEntity(*printer.store, typeOf.type))
		return appendFunctionType(printer, typeOf.type);
	return appendResolvedEntity(printer, typeOf.type);
}

private bool isFunctionTypeEntity(ref const ecrs.context.Context store, ecrs.registry.EntityId entity) {
	return ecrs.context.hasComponent!(doir.core.components.ast.FunctionInputs)(store, entity)
		&& !ecrs.context.hasComponent!(doir.core.components.ast.Call)(store, entity)
		&& !ecrs.context.hasComponent!(doir.core.components.ast.LookupCall)(store, entity);
}

// bounded: `maxPrintDepth`, guarded by caller `appendResolvedEntity`
private bool appendPointerInformation(ref Printer printer, ref const doir.core.components.types.PointerInformation pointer) {
	final switch (pointer.kind) {
		case doir.core.components.types.PointerKind.pointer:
			if (!tokens(printer, "std.types.pointer")) return false;
			printer.attached = true;
			return tokens(printer, "(") && appendResolvedEntity(printer, pointer.pointee) && tokens(printer, ")");
		case doir.core.components.types.PointerKind.functionPointer:
			if (!tokens(printer, "std.types.function_pointer")) return false;
			printer.attached = true;
			return tokens(printer, "(") && appendResolvedEntity(printer, pointer.pointee) && tokens(printer, ")");
		case doir.core.components.types.PointerKind.array:
			if (!tokens(printer, "std.types.array")) return false;
			printer.attached = true;
			return tokens(printer, "(") && appendResolvedEntity(printer, pointer.pointee) && tokens(printer, ",")
				&& space(printer) && fp.string.append(printer.out_, pointer.elementCount) && tokens(printer, ")");
		case doir.core.components.types.PointerKind.vector:
			if (!tokens(printer, "std.types.vector")) return false;
			printer.attached = true;
			return tokens(printer, "(") && appendResolvedEntity(printer, pointer.pointee) && tokens(printer, ",")
				&& space(printer) && fp.string.append(printer.out_, pointer.elementCount) && tokens(printer, ")");
	}
}

// bounded: `maxPrintDepth`, resolved type/pointer reconstruction depth
private bool appendResolvedEntity(ref Printer printer, ecrs.registry.EntityId entity) {
	if (printer.depth >= maxPrintDepth) return false;
	++printer.depth;
	scope(exit) --printer.depth;
	auto store = printer.store;
	if (entity == ecrs.registry.invalidEntity) return tokens(printer, "_");
	ecrs.registry.EntityId target = entity;
	if (!ecrs.context.hasComponent!(doir.core.components.ast.Name)(*store, target)) {
		if (const made = ecrs.context.findComponent!(doir.core.components.semantics.MadeFor)(*store, target))
			if (made.declaration != ecrs.registry.invalidEntity && made.declaration != target) target = made.declaration;
	}
	if (!ecrs.context.hasComponent!(doir.core.components.ast.Name)(*store, target)) {
		if (const pointer = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*store, target))
			return appendPointerInformation(printer, *pointer);
		if (printer.debugMode || printer.emitIr) return appendUnnamedDebugValue(printer, entity);
		return tokens(printer, "_");
	}
	doir.core.strings.StringId[32] chain;
	size_t count = 0;
	ecrs.registry.EntityId cursor = target;
	while (cursor != ecrs.registry.invalidEntity && count < chain.length) {
		const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, cursor);
		if (named !is null) chain[count++] = named.value;
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, cursor);
		if (parent is null) break;
		cursor = parent.parent;
	}
	if (count == 0) return tokens(printer, "_");
	fp.string.String joined;
	scope(exit) fp.string.free(joined);
	foreach_reverse (index; 0 .. count) {
		if ((index + 1 < count && !fp.string.append(joined, '.'))
			|| !fp.string.concatenate(joined, doir.core.strings.text(*printer.strings, chain[index])))
			return false;
	}
	const text = fp.string.slice(joined);
	if (!space(printer)) return false;
	if (isPlain(text)) return fp.string.concatenate(printer.out_, text);
	return fp.string.concatenate(printer.out_, `%"`) && appendEscaped(printer.out_, text) && fp.string.concatenate(printer.out_, `"`);
}

// bounded: doir.core.limits.maxNesting, the deepest function types a commit builds
// `(a: T, b: U = 5) -> V`, from function type `functionType`'s parameters and return type (`R-Param`, `F-Default`).
private bool appendFunctionType(ref Printer printer, ecrs.registry.EntityId functionType) {
	if (printer.depth >= maxPrintDepth) return false;
	++printer.depth;
	scope(exit) --printer.depth;
	if (!tokens(printer, "(")) return false;
	if (printer.debugMode || printer.emitIr) printer.attached = true;
	foreach (i, entry; fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(*printer.store, functionType).related)) {
		if (i) {
			if (printer.debugMode || printer.emitIr) printer.attached = true;
			if (!tokens(printer, ",")) return false;
		}
		if (!appendOwnName(printer, entry)) return false;
		if (printer.debugMode || printer.emitIr) printer.attached = true;
		if (!tokens(printer, ":")) return false;
		if (const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*printer.store, entry)) {
			if ((flags.flags & doir.core.components.ast.Flags.AlwaysComptime) != 0 && !tokens(printer, "comptime"))
				return false;
		}
		if (!appendType(printer, entry, true)) return false;
		if (auto constant = ecrs.context.findComponent!(doir.core.components.ast.ConstantVal)(*printer.store, entry)) {
			if (!tokens(printer, "=") || !appendConstant(printer, entry, true, *constant)) return false;
		} else if (auto value = ecrs.context.findComponent!(doir.core.components.ast.LookupValue)(*printer.store, entry))
			if (!tokens(printer, "=") || !appendName(printer, value.name)) return false;
	}
	if (printer.debugMode || printer.emitIr) printer.attached = true;
	if (!tokens(printer, ")")) return false;
	if (auto lookup = ecrs.context.findComponent!(doir.core.components.ast.LookupFunctionReturn)(*printer.store, functionType)) return tokens(printer, "->") && appendName(printer, lookup.name);
	if (auto returned = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*printer.store, functionType)) {
		if (isFunctionTypeEntity(*printer.store, returned.type))
			return tokens(printer, "->") && appendFunctionType(printer, returned.type);
		return tokens(printer, "->") && appendResolvedEntity(printer, returned.type);
	}
	return true;
}

// The source annotation `<"file":3-4:5>`: lines, then columns, each a range only where start and end differ (`AT-Source`).
private bool appendAnnotation(ref Printer printer, ref const doir.core.components.source.SourceAnnotation annotation) {
	const at = annotation.location;
	// A quote in the name would end the quoted form early; the bare form ends at the first `:`.
	immutable quoted = fp.string.find(at.file, `"`, 0) == fp.pointer.notFound;
	if (!tokens(printer, quoted ? `<"` : "<") || !fp.string.concatenate(printer.out_, at.file) || !fp.string.concatenate(printer.out_, quoted ? `":` : ":")) return false;
	if (!fp.string.append(printer.out_, at.start.line)) return false;
	if (at.end.line != at.start.line && !fp.string.append(printer.out_, "-", at.end.line)) return false;
	if (!fp.string.append(printer.out_, ":", at.start.column)) return false;
	if (at.end.column != at.start.column && !fp.string.append(printer.out_, "-", at.end.column)) return false;
	return fp.string.concatenate(printer.out_, ">");
}

private bool appendBlock(ref Printer printer, ecrs.registry.EntityId block) {
	if (printer.depth >= maxPrintDepth) return false;
	++printer.depth;
	scope(exit) --printer.depth;
	foreach (entity; fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(*printer.store, block).related))
		if (!appendDeclaration(printer, entity)) return false;
	return true;
}

private bool isHumanizedFunctionBodyOmitted(ref const Printer printer, ecrs.registry.EntityId entity, ulong set) {
	if (!printer.humanize) return false;
	if (ecrs.context.hasComponent!(doir.core.components.semantics.LazyBody)(*printer.store, entity)) return true;
	if (!printer.interfaceOnly) return false;
	if ((set & doir.core.components.ast.Flags.Namespace) != 0) return false;
	if (ecrs.context.hasComponent!(doir.core.components.ast.TypeDefinition)(*printer.store, entity)) return false;
	const typeOf = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*printer.store, entity);
	if (typeOf is null) return false;
	return doir.core.types.shapeOf(*printer.store, doir.core.types.through(*printer.store, typeOf.type)) == doir.core.types.Shape.function_;
}

private bool appendHumanizedComptime(ref Printer printer, ref const doir.core.components.semantics.Comptime value) {
	if (!tokens(printer, "=")) return false;
	final switch (value.kind) {
		case doir.core.components.semantics.ComptimeKind.none:
			return tokens(printer, "_");
		case doir.core.components.semantics.ComptimeKind.integer:
			return space(printer) && fp.string.append(printer.out_, value.bits);
		case doir.core.components.semantics.ComptimeKind.wideInteger:
			return space(printer) && appendWideIntegerHex(printer, doir.core.strings.StringId(cast(uint) value.bits), false);
		case doir.core.components.semantics.ComptimeKind.float_:
			double asDouble;
			asDouble = *cast(const(double)*) &value.bits;
			if (asDouble != asDouble) return tokens(printer, "std.numbers.not_a_number(std.f64)");
			return space(printer) && appendFloat(printer.out_, asDouble);
		case doir.core.components.semantics.ComptimeKind.wideFloat:
			ubyte[16] f80Bytes = 0;
			if (!doir.core.wide_numbers.readWideBytes(*printer.strings, value.bits, f80Bytes))
				return tokens(printer, "_");
			immutable asF80 = doir.core.wide_numbers.f80FromBytes(f80Bytes);
			if (doir.core.wide_numbers.f80IsNaN(asF80)) return tokens(printer, "std.numbers.not_a_number(std.f80)");
			if (doir.core.wide_numbers.f80IsInf(asF80)) return tokens(printer, "std.numbers.infinity(std.f80)");
			immutable f64Bits = doir.core.wide_numbers.f80ToF64(asF80);
			double asF64;
			asF64 = *cast(const(double)*) &f64Bits;
			return space(printer) && appendFloat(printer.out_, asF64);
		case doir.core.components.semantics.ComptimeKind.bytes:
			const bytes = doir.core.strings.text(*printer.strings, doir.core.strings.StringId(cast(uint) value.bits));
			return space(printer) && fp.string.concatenate(printer.out_, `"`) && appendEscaped(printer.out_, bytes) && fp.string.concatenate(printer.out_, `"`);
		case doir.core.components.semantics.ComptimeKind.entity:
		case doir.core.components.semantics.ComptimeKind.staticPointer:
		case doir.core.components.semantics.ComptimeKind.pointer:
		case doir.core.components.semantics.ComptimeKind.vector:
		case doir.core.components.semantics.ComptimeKind.coreAttribute:
			return appendResolvedEntity(printer, value.entity);
	}
}

private bool appendFrozenModifiersComment(ref Printer printer, ecrs.registry.EntityId entity) {
	if (!printer.humanize) return true;
	const frozen = ecrs.context.findComponent!(doir.core.components.effects.FrozenFlags)(*printer.store, entity);
	if (frozen is null) return true;
	static immutable ulong[7] flags = [
		doir.core.components.ast.Flags.AlwaysComptime,
		doir.core.components.ast.Flags.NeverComptime,
		doir.core.components.ast.Flags.Inline,
		doir.core.components.ast.Flags.NeverInline,
		doir.core.components.ast.Flags.Pure,
		doir.core.components.ast.Flags.Tail,
		doir.core.components.ast.Flags.Packed,
	];
	static immutable string[7] names = ["always_comptime", "never_comptime", "always_inline", "never_inline", "pure", "tail", "packed"];
	bool any = false;
	foreach (index, flag; flags) {
		if ((frozen.flags & flag) == 0) continue;
		if (!any && !fp.string.concatenate(printer.out_, " // modifiers: ")) return false;
		if (any && !fp.string.concatenate(printer.out_, ", ")) return false;
		if (!fp.string.concatenate(printer.out_, names[index])) return false;
		any = true;
	}
	return true;
}

private const(char)[] callPrefixOf(ulong set) {
	if (set & doir.core.components.ast.Flags.Inline) return "inline";
	if (set & doir.core.components.ast.Flags.Flatten) return "flatten";
	if (set & doir.core.components.ast.Flags.Tail) return "tail";
	return "";
}

private bool appendResolvedCallValue(ref Printer printer, ecrs.registry.EntityId entity, ulong set, ecrs.registry.EntityId callee) {
	const prefix = callPrefixOf(set);
	if (!tokens(printer, "=") || (prefix.length && !tokens(printer, prefix)) || !appendResolvedEntity(printer, callee)) return false;
	printer.attached = true;
	if (!tokens(printer, "(")) return false;
	if (printer.debugMode || printer.emitIr) printer.attached = true;
	if (const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*printer.store, entity))
		foreach (i, argument; fp.dynarray.slice(inputs.related)) {
			if (i) {
				if (printer.debugMode || printer.emitIr) printer.attached = true;
				if (!tokens(printer, ",")) return false;
			}
			if (!appendResolvedEntity(printer, argument)) return false;
		}
	if (printer.debugMode || printer.emitIr) printer.attached = true;
	return tokens(printer, ")");
}

private bool appendHumanizedFallbackValue(ref Printer printer, ecrs.registry.EntityId entity) {
	if ((!printer.humanize && !printer.debugMode && !printer.emitIr) || ecrs.context.hasComponent!(doir.core.components.semantics.LazyBody)(*printer.store, entity))
		return true;
	if (printer.debugMode || printer.emitIr) {
		if (const resolvedAlias = ecrs.context.findComponent!(doir.core.components.ast.Alias)(*printer.store, entity)) {
			if (!ecrs.context.hasComponent!(doir.core.components.ast.LookupAlias)(*printer.store, entity)
				&& resolvedAlias.target != ecrs.registry.invalidEntity && resolvedAlias.target != entity)
				return tokens(printer, "=") && appendResolvedEntity(printer, resolvedAlias.target);
		}
	}
	const folded = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*printer.store, entity);
	if (folded is null) return true;
	if (folded.kind == doir.core.components.semantics.ComptimeKind.integer
		|| folded.kind == doir.core.components.semantics.ComptimeKind.float_
		|| folded.kind == doir.core.components.semantics.ComptimeKind.bytes
		|| doir.core.components.semantics.isWideNumberKind(folded.kind))
		return appendHumanizedComptime(printer, *folded);
	return true;
}

private bool appendLookupCallValue(ref Printer printer, ecrs.registry.EntityId entity, ulong set, doir.core.strings.StringId calleeName) {
	const prefix = callPrefixOf(set);
	if (!tokens(printer, "=") || (prefix.length && !tokens(printer, prefix)) || !appendName(printer, calleeName)) return false;
	printer.attached = true;
	if (!tokens(printer, "(")) return false;
	if (printer.debugMode || printer.emitIr) printer.attached = true;
	foreach (i, argument; fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.LookupFunctionInputs)(*printer.store, entity).names)) {
		if (i) {
			if (printer.debugMode || printer.emitIr) printer.attached = true;
			if (!tokens(printer, ",")) return false;
		}
		if (!appendName(printer, argument)) return false;
	}
	if (printer.debugMode || printer.emitIr) printer.attached = true;
	return tokens(printer, ")");
}

private bool appendDeclarationValue(ref Printer printer, ecrs.registry.EntityId entity, ulong set, const(doir.core.components.ast.Block)* block, const(doir.core.components.ast.LookupValue)* reference) {
	auto store = printer.store;
	if (block !is null) {
		if (isHumanizedFunctionBodyOmitted(printer, entity, set)) return true;
		if (printer.debugMode || printer.emitIr) {
			if (!tokens(printer, "= {")) return false;
			if (printer.debugMode && !appendDebugAnnotation(printer, entity)) return false;
			if (!fp.string.concatenate(printer.out_, "\n")) return false;
			++printer.indent;
			immutable ok = (!printer.debugMode || appendDebugParamsLine(printer, entity)) && appendBlock(printer, entity);
			--printer.indent;
			return ok && appendIndent(printer) && fp.string.concatenate(printer.out_, "}");
		}
		return tokens(printer, "= {\n") && appendBlock(printer, entity) && fp.string.concatenate(printer.out_, "}");
	}
	if (auto constant = ecrs.context.findComponent!(doir.core.components.ast.ConstantVal)(*store, entity))
		return tokens(printer, "=") && appendConstant(printer, entity, false, *constant);
	if (auto callee = ecrs.context.findComponent!(doir.core.components.ast.LookupCall)(*store, entity))
		return appendLookupCallValue(printer, entity, set, callee.name);
	if (printer.humanize || printer.debugMode || printer.emitIr)
		if (auto resolvedCall = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, entity))
			return appendResolvedCallValue(printer, entity, set, resolvedCall.callee);
	if (reference !is null) return tokens(printer, "=") && appendName(printer, reference.name);
	if (isFunctionTypeEntity(*store, entity))
		return tokens(printer, "=") && appendFunctionType(printer, entity);
	return appendHumanizedFallbackValue(printer, entity);
}

// One `assignment` of `doir.peg`, the forms `doir.core.builders` documents, ended by a newline.
// bounded: `maxPrintDepth`, declaration and proxy re-export nesting
private bool appendDeclaration(ref Printer printer, ecrs.registry.EntityId entity) {
	auto store = printer.store;
	if (printer.humanize && ecrs.context.hasComponent!(doir.core.components.semantics.ImportedView)(*store, entity))
		return true;
	// Synthesized re-export proxies (no `LookupAlias`, carrying resolved `Alias`) inline their bundled target's signature/body in humanized output.
	if (printer.humanize && !ecrs.context.hasComponent!(doir.core.components.ast.LookupAlias)(*store, entity)) {
		if (const resolvedAlias = ecrs.context.findComponent!(doir.core.components.ast.Alias)(*store, entity)) {
			if (resolvedAlias.target != ecrs.registry.invalidEntity && resolvedAlias.target != entity && printer.depth < maxPrintDepth) {
				++printer.depth;
				scope(exit) --printer.depth;
				return appendDeclaration(printer, resolvedAlias.target);
			}
		}
	}
	if ((printer.debugMode || printer.emitIr) && !appendIndent(printer)) return false;
	const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*store, entity);
	immutable set = flags is null ? doir.core.components.ast.Flags.None : flags.flags;
	if ((set & doir.core.components.ast.Flags.Export) && !tokens(printer, "export")) return false;
	if ((set & doir.core.components.ast.Flags.Internal) && !tokens(printer, "internal")) return false;
	if (!appendOwnName(printer, entity) || !tokens(printer, ":")) return false;

	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, entity);
	auto alias_ = ecrs.context.findComponent!(doir.core.components.ast.LookupAlias)(*store, entity);
	auto reference = ecrs.context.findComponent!(doir.core.components.ast.LookupValue)(*store, entity);
	bool ok;
	if (set & doir.core.components.ast.Flags.Namespace) ok = tokens(printer, "namespace");
	else if (alias_ !is null) ok = tokens(printer, "alias =") && appendName(printer, alias_.name);
	else {
		// The parser reads `type` and `namespace` before a block, and `alias` before a name, as other forms (`WF-Kind`).
		bool quote = false;
		if (auto lookup = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(*store, entity)) {
			const typeName = doir.core.strings.text(*printer.strings, lookup.name);
			immutable aggregate = ecrs.context.hasComponent!(doir.core.components.ast.TypeDefinition)(*store, entity);
			quote = (block !is null && !aggregate && (typeName == "type" || typeName == "namespace")) || (reference !is null && typeName == "alias");
		}
		ok = appendType(printer, entity, false, quote);
	}
	if (!ok || !appendDeclarationValue(printer, entity, set, block, reference)) return false;

	if (auto annotation = ecrs.context.findComponent!(doir.core.components.source.SourceAnnotation)(*store, entity))
		if (!appendAnnotation(printer, *annotation)) return false;
	if (printer.debugMode) {
		if (block is null && !appendDebugAnnotation(printer, entity)) return false;
	} else if (!appendFrozenModifiersComment(printer, entity)) {
		return false;
	}
	return fp.string.concatenate(printer.out_, "\n");
}

/// Prints the declarations of `block`, a file's root block (`doir.source.rootOf`) or a block or namespace in one, returning a new fp string the caller releases with `fp.string.free`; an empty block gives a null `char*`, the empty fp string.
/// Parsing the text back builds an equivalent store; see the module documentation for what it leaves out.
///
/// Returns null if an allocation was refused.
///
/// Params:
///   store = Input `store`.
///   strings = Input `strings`.
///   block = Input `block`.
///
/// Returns: Result of the operation.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import fp.string;
/// static import doir.core.builders;
/// static import doir.core.strings;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// auto root = doir.core.builders.createRoot(store);
/// auto math = doir.core.builders.pushNamespace(root, doir.core.strings.intern(strings, "math"));
/// cast(void) doir.core.builders.pushValueless(math, doir.core.strings.intern(strings, "pi"), doir.core.strings.intern(strings, "std.f64"));
/// auto text = print(store, strings, root.block).get;
/// scope(exit) fp.string.free(text);
/// assert(fp.string.slice(text) == "math : namespace = {\n\tpi : std.f64\n}\n");
/// ---
std.typecons.Nullable!(fp.string.String) print(ref const ecrs.context.Context store, ref const doir.core.strings.Strings strings, ecrs.registry.EntityId block) {
	auto printer = Printer(&store, &strings);
	scope(exit) fp.string.free(printer.out_);
	doir.format.Formatted layout;
	scope(exit) doir.format.free(layout);
	fp.string.String out_;
	if (!appendBlock(printer, block) || !doir.format.format(fp.string.slice(printer.out_), 0, layout) || !doir.format.apply(fp.string.slice(printer.out_), layout, out_)) {
		fp.string.free(out_);
		return typeof(return).init;
	}
	return typeof(return)(out_);
}

private void formatHex64(ulong value, ref char[16] buffer) {
	static immutable char[16] hexDigits = "0123456789abcdef";
	foreach_reverse (index; 0 .. 16) {
		buffer[index] = hexDigits[value & 0xF];
		value >>= 4;
	}
}

private bool appendHumanizedHeader(ref fp.string.String out_, ref const doir.core.modules.ModuleHeader header, HumanizeView view) {
	const sourcePath = fp.string.slice(header.sourcePath);
	if (sourcePath.length > 0 && !fp.string.append(out_, "// module: ", sourcePath, "\n")) return false;
	const portableText = doir.core.modules.isPortable(header) ? "true" : "false";
	const unifiedText = doir.core.modules.isUnified(header) ? "true" : "false";
	const viewText = view == HumanizeView.interfaceOnly ? "interface-only" : "full";
	if (!fp.string.append(out_, "// format: DOIM v", header.version_, " (unified: ", unifiedText, ", portable: ", portableText, ", view: ", viewText, ")\n"))
		return false;
	char[16] hashBuf;
	formatHex64(header.interfaceHash, hashBuf);
	if (!fp.string.append(out_, "// interface_hash: 0x", hashBuf[], "\n")) return false;
	if (!doir.core.modules.isPortable(header) && header.targetFingerprint != 0) {
		formatHex64(header.targetFingerprint, hashBuf);
		if (!fp.string.append(out_, "// target_fingerprint: 0x", hashBuf[], "\n")) return false;
	}
	foreach (ref dep; fp.dynarray.slice(header.dependencies)) {
		formatHex64(dep.interfaceHash, hashBuf);
		if (!fp.string.append(out_, "// dependency: ", fp.string.slice(dep.relPath), " (interface_hash: 0x", hashBuf[], ")\n"))
			return false;
	}
	return true;
}

/// Prints a loaded `.bin.doir` module block (`root`) as human-readable formatted `.doir` source with module metadata comments (`doir --humanize`).
/// Reconstructs qualified names from resolved entity references when `Lookup*` components are absent, annotates frozen modifiers, and omits function bodies when `view == HumanizeView.interfaceOnly` or `LazyBody` is present.
///
/// Params:
///   store = Context holding the loaded module entities.
///   strings = Interned string table for `store`.
///   root = Loaded module root block entity.
///   header = Parsed `.bin.doir` header supplying metadata comments.
///   view = Full hydrated source or prototype-only interface view.
///
/// Returns: Owned formatted `.doir` source string, or empty `Nullable` on refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
/// static import doir.core.modules;
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import fp.string;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// auto root = doir.core.builders.createRoot(store);
/// cast(void) doir.core.builders.pushValueless(root, doir.core.strings.intern(strings, "pi"), doir.core.strings.intern(strings, "std.f64"));
/// doir.core.modules.ModuleHeader header;
/// header.version_ = 1;
/// auto text = printHumanized(store, strings, root.block, header, HumanizeView.interfaceOnly).get;
/// scope(exit) fp.string.free(text);
/// assert(fp.string.contains(fp.string.slice(text), "pi : std.f64"));
/// ---
std.typecons.Nullable!(fp.string.String) printHumanized(ref const ecrs.context.Context store, ref const doir.core.strings.Strings strings, ecrs.registry.EntityId root, ref const doir.core.modules.ModuleHeader header, HumanizeView view = HumanizeView.full) {
	auto printer = Printer(&store, &strings);
	printer.humanize = true;
	printer.interfaceOnly = view == HumanizeView.interfaceOnly;
	scope(exit) fp.string.free(printer.out_);
	if (!appendHumanizedHeader(printer.out_, header, view) || !appendBlock(printer, root))
		return typeof(return).init;
	doir.format.Formatted layout;
	scope(exit) doir.format.free(layout);
	fp.string.String out_;
	if (!doir.format.format(fp.string.slice(printer.out_), 0, layout) || !doir.format.apply(fp.string.slice(printer.out_), layout, out_)) {
		fp.string.free(out_);
		return typeof(return).init;
	}
	return typeof(return)(out_);
}

/// Prints a single declaration entity (`entity`) in humanized interface-only form (omitting function bodies), used by LSP hover for source-less `.bin.doir` imports.
///
/// Params:
///   store = Context holding `entity`.
///   strings = Interned string table for `store`.
///   entity = Declaration entity to format.
///
/// Returns: Owned formatted declaration string (trimmed of trailing newline), or empty `Nullable` on refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import fp.string;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// auto root = doir.core.builders.createRoot(store);
/// immutable decl = doir.core.builders.pushValueless(root, doir.core.strings.intern(strings, "pi"), doir.core.strings.intern(strings, "std.f64"));
/// auto text = printDeclaration(store, strings, decl).get;
/// scope(exit) fp.string.free(text);
/// assert(fp.string.slice(text) == "pi : std.f64");
/// ---
std.typecons.Nullable!(fp.string.String) printDeclaration(ref const ecrs.context.Context store, ref const doir.core.strings.Strings strings, ecrs.registry.EntityId entity) {
	auto printer = Printer(&store, &strings);
	printer.humanize = true;
	printer.interfaceOnly = true;
	scope(exit) fp.string.free(printer.out_);
	if (!appendDeclaration(printer, entity)) return typeof(return).init;
	doir.format.Formatted layout;
	scope(exit) doir.format.free(layout);
	fp.string.String out_;
	if (!doir.format.format(fp.string.slice(printer.out_), 0, layout) || !doir.format.apply(fp.string.slice(printer.out_), layout, out_)) {
		fp.string.free(out_);
		return typeof(return).init;
	}
	const trimmed = fp.string.trimEnd(fp.string.slice(out_));
	const copy = fp.string.clone(trimmed);
	fp.string.free(out_);
	if (copy.isNull && trimmed.length > 0) return typeof(return).init;
	return typeof(return)(copy.isNull ? fp.string.String.init : cast(fp.string.String) copy.get);
}


// --- debug printing ----------------------------------------------------------

private bool appendUnnamedDebugValue(ref Printer printer, ecrs.registry.EntityId entity) {
	if (!space(printer)) return false;
	if (const folded = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*printer.store, entity)) {
		if (folded.kind == doir.core.components.semantics.ComptimeKind.integer)
			return fp.string.append(printer.out_, folded.bits);
		if (folded.kind == doir.core.components.semantics.ComptimeKind.bytes) {
			const rawBytes = doir.core.strings.text(*printer.strings, doir.core.strings.StringId(cast(uint) folded.bits));
			const shown = rawBytes.length > 32 ? rawBytes[0 .. 32] : rawBytes;
			return fp.string.concatenate(printer.out_, `"`) && appendEscaped(printer.out_, shown)
				&& (rawBytes.length <= 32 || fp.string.concatenate(printer.out_, "..."))
				&& fp.string.concatenate(printer.out_, `"`);
		}
		if (folded.kind == doir.core.components.semantics.ComptimeKind.staticPointer)
			return fp.string.concatenate(printer.out_, "&") && appendShortEntity(printer, folded.entity);
	}
	return fp.string.append(printer.out_, "%", entity);
}

private bool appendIndent(ref Printer printer) {
	foreach (_; 0 .. printer.indent)
		if (!fp.string.append(printer.out_, '\t')) return false;
	return true;
}

private const(char)[] pointerKindName(doir.core.components.types.PointerKind kind) {
	final switch (kind) {
		case doir.core.components.types.PointerKind.pointer: return "ptr";
		case doir.core.components.types.PointerKind.array: return "array";
		case doir.core.components.types.PointerKind.functionPointer: return "fnptr";
		case doir.core.components.types.PointerKind.vector: return "vec";
	}
}

private const(char)[] staticRoleName(doir.core.components.types.StaticRole role) {
	final switch (role) {
		case doir.core.components.types.StaticRole.zero: return "zero";
		case doir.core.components.types.StaticRole.data: return "data";
		case doir.core.components.types.StaticRole.readOnly: return "rodata";
		case doir.core.components.types.StaticRole.threadLocal: return "tls";
	}
}

private const(char)[] regionRoleName(doir.core.components.lowering.RegionRole role) {
	final switch (role) {
		case doir.core.components.lowering.RegionRole.statement: return "statement";
		case doir.core.components.lowering.RegionRole.ifThen: return "if_then";
		case doir.core.components.lowering.RegionRole.ifElse: return "if_else";
		case doir.core.components.lowering.RegionRole.ifJoin: return "if_join";
		case doir.core.components.lowering.RegionRole.loopHeader: return "loop_header";
		case doir.core.components.lowering.RegionRole.loopBody: return "loop_body";
		case doir.core.components.lowering.RegionRole.loopStep: return "loop_step";
		case doir.core.components.lowering.RegionRole.loopExit: return "loop_exit";
		case doir.core.components.lowering.RegionRole.loopBackEdge: return "loop_back_edge";
	}
}

private const(char)[] effectKindName(doir.core.components.lowering.EffectKind kind) {
	final switch (kind) {
		case doir.core.components.lowering.EffectKind.pure_: return "pure";
		case doir.core.components.lowering.EffectKind.memoryRead: return "mem_read";
		case doir.core.components.lowering.EffectKind.memoryWrite: return "mem_write";
		case doir.core.components.lowering.EffectKind.volatileIo: return "volatile_io";
		case doir.core.components.lowering.EffectKind.atomic: return "atomic";
		case doir.core.components.lowering.EffectKind.osEffect: return "os";
		case doir.core.components.lowering.EffectKind.call: return "call";
		case doir.core.components.lowering.EffectKind.bridgeBarrier: return "bridge";
	}
}

private bool appendShortEntity(ref Printer printer, ecrs.registry.EntityId entity) {
	if (entity == ecrs.registry.invalidEntity) return fp.string.concatenate(printer.out_, "#invalid");
	if (!fp.string.append(printer.out_, "#", entity)) return false;
	auto store = printer.store;
	ecrs.registry.EntityId namedEntity = entity;
	if (!ecrs.context.hasComponent!(doir.core.components.ast.Name)(*store, namedEntity)) {
		if (const made = ecrs.context.findComponent!(doir.core.components.semantics.MadeFor)(*store, namedEntity))
			if (made.declaration != ecrs.registry.invalidEntity && made.declaration != namedEntity) namedEntity = made.declaration;
	}
	if (const nameComp = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, namedEntity)) {
		const text = doir.core.strings.text(*printer.strings, nameComp.value);
		if (text.length > 0) return fp.string.append(printer.out_, "(", text, ")");
	}
	if (const ptr = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*store, entity))
		return fp.string.append(printer.out_, "(", pointerKindName(ptr.kind), ")");
	return true;
}

private bool appendDebugFlags(ref Printer printer, ecrs.registry.EntityId entity) {
	const frozen = ecrs.context.findComponent!(doir.core.components.effects.FrozenFlags)(*printer.store, entity);
	const raw = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*printer.store, entity);
	immutable mask = frozen !is null ? frozen.flags : (raw !is null ? raw.flags : doir.core.components.ast.Flags.None);
	if (mask == doir.core.components.ast.Flags.None) return true;
	static immutable ulong[23] flagBits = [
		doir.core.components.ast.Flags.Valueless, doir.core.components.ast.Flags.Namespace,
		doir.core.components.ast.Flags.Export, doir.core.components.ast.Flags.Internal,
		doir.core.components.ast.Flags.Comptime,
		doir.core.components.ast.Flags.AlwaysComptime, doir.core.components.ast.Flags.NeverComptime,
		doir.core.components.ast.Flags.Union, doir.core.components.ast.Flags.Packed,
		doir.core.components.ast.Flags.Signed, doir.core.components.ast.Flags.Float,
		doir.core.components.ast.Flags.BFloat, doir.core.components.ast.Flags.ReadOnly,
		doir.core.components.ast.Flags.Inline, doir.core.components.ast.Flags.NeverInline,
		doir.core.components.ast.Flags.Flatten, doir.core.components.ast.Flags.Tail,
		doir.core.components.ast.Flags.Terminator, doir.core.components.ast.Flags.Pure,
		doir.core.components.ast.Flags.Integer, doir.core.components.ast.Flags.Vector,
		doir.core.components.ast.Flags.ExtendedFloat, doir.core.components.ast.Flags.Complex,
	];
	static immutable string[23] flagNames = [
		"Valueless", "Namespace", "Export", "Internal", "Comptime", "AlwaysComptime", "NeverComptime",
		"Union", "Packed", "Signed", "Float", "BFloat", "ReadOnly", "Inline", "NeverInline",
		"Flatten", "Tail", "Terminator", "Pure", "Integer", "Vector", "ExtendedFloat", "Complex",
	];
	if (!fp.string.concatenate(printer.out_, frozen !is null ? " | flags(frozen)=[" : " | flags=[")) return false;
	bool wroteAny = false;
	foreach (index, bit; flagBits) {
		if ((mask & bit) == 0) continue;
		if ((wroteAny && !fp.string.concatenate(printer.out_, ", ")) || !fp.string.concatenate(printer.out_, flagNames[index]))
			return false;
		wroteAny = true;
	}
	return fp.string.concatenate(printer.out_, "]");
}

private bool appendDebugComptime(ref Printer printer, ref const doir.core.components.semantics.Comptime value) {
	if (!fp.string.concatenate(printer.out_, " | comptime=")) return false;
	final switch (value.kind) {
		case doir.core.components.semantics.ComptimeKind.none:
			return fp.string.concatenate(printer.out_, "void");
		case doir.core.components.semantics.ComptimeKind.integer:
			return fp.string.append(printer.out_, value.bits);
		case doir.core.components.semantics.ComptimeKind.wideInteger:
			return appendWideIntegerHex(printer, doir.core.strings.StringId(cast(uint) value.bits), false);
		case doir.core.components.semantics.ComptimeKind.float_:
			double asDouble;
			asDouble = *cast(const(double)*) &value.bits;
			if (asDouble != asDouble) return fp.string.concatenate(printer.out_, "nan");
			return appendFloat(printer.out_, asDouble);
		case doir.core.components.semantics.ComptimeKind.wideFloat:
			ubyte[16] f80Bytes = 0;
			if (!doir.core.wide_numbers.readWideBytes(*printer.strings, value.bits, f80Bytes))
				return fp.string.concatenate(printer.out_, "f80(?)");
			immutable decoded = doir.core.wide_numbers.f80FromBytes(f80Bytes);
			char[16] sigHex;
			formatHex64(decoded.sig, sigHex);
			return fp.string.append(printer.out_, "f80(se=", decoded.se, ", sig=0x", sigHex[], ")");
		case doir.core.components.semantics.ComptimeKind.bytes:
			const rawBytes = doir.core.strings.text(*printer.strings, doir.core.strings.StringId(cast(uint) value.bits));
			const shown = rawBytes.length > 48 ? rawBytes[0 .. 48] : rawBytes;
			if (!fp.string.concatenate(printer.out_, `"`) || !appendEscaped(printer.out_, shown)) return false;
			if (rawBytes.length > 48 && !fp.string.concatenate(printer.out_, "...")) return false;
			return fp.string.concatenate(printer.out_, `"`);
		case doir.core.components.semantics.ComptimeKind.entity:
			return appendShortEntity(printer, value.entity);
		case doir.core.components.semantics.ComptimeKind.staticPointer:
			return fp.string.concatenate(printer.out_, "static(") && appendShortEntity(printer, value.entity)
				&& fp.string.append(printer.out_, "+", value.bits, ")");
		case doir.core.components.semantics.ComptimeKind.pointer:
			char[16] hexBuf;
			formatHex64(value.bits, hexBuf);
			return fp.string.append(printer.out_, "ptr(0x", hexBuf[], ", type=") && appendShortEntity(printer, value.entity)
				&& fp.string.concatenate(printer.out_, ")");
		case doir.core.components.semantics.ComptimeKind.vector:
			const laneBytes = doir.core.strings.text(*printer.strings, doir.core.strings.StringId(cast(uint) value.bits));
			return fp.string.concatenate(printer.out_, "vec(") && appendShortEntity(printer, value.entity)
				&& fp.string.append(printer.out_, ", ", laneBytes.length, "B)");
		case doir.core.components.semantics.ComptimeKind.coreAttribute:
			immutable attrId = value.bits & 0xFFFF_FFFFUL;
			return fp.string.append(printer.out_, "core_attr(id=", attrId, ", target=") && appendShortEntity(printer, value.entity)
				&& fp.string.concatenate(printer.out_, ")");
	}
}

private bool appendDebugOverrideInfo(ref Printer printer, ecrs.registry.EntityId entity) {
	auto store = printer.store;
	if (const linker = ecrs.context.findComponent!(doir.core.components.types.LinkerMetadata)(*store, entity)) {
		if (linker.binding == doir.core.components.types.LinkerBinding.weak && !fp.string.concatenate(printer.out_, " | weak")) return false;
		if (linker.binding == doir.core.components.types.LinkerBinding.strong && !fp.string.concatenate(printer.out_, " | strong")) return false;
		if (linker.visibility == doir.core.components.types.LinkerVisibility.hidden && !fp.string.concatenate(printer.out_, " | hidden")) return false;
		if (linker.visibility == doir.core.components.types.LinkerVisibility.protected_ && !fp.string.concatenate(printer.out_, " | protected")) return false;
		if (linker.visibility == doir.core.components.types.LinkerVisibility.explicitDefault && !fp.string.concatenate(printer.out_, " | visibility=default")) return false;
		if (linker.sectionGroup != doir.core.strings.unnamed)
			if (!fp.string.append(printer.out_, ` | group="`, doir.core.strings.text(*printer.strings, linker.sectionGroup), `"`)) return false;
		if (linker.symbolVersion != doir.core.strings.unnamed)
			if (!fp.string.append(printer.out_, ` | ver="`, doir.core.strings.text(*printer.strings, linker.symbolVersion), `"`)) return false;
		if (linker.sectionName != doir.core.strings.unnamed)
			if (!fp.string.append(printer.out_, ` | section="`, doir.core.strings.text(*printer.strings, linker.sectionName), `"`)) return false;
		if (linker.initializationPriority != 0 && !fp.string.append(printer.out_, " | init_prio=", linker.initializationPriority)) return false;
	}
	if (const abiOv = ecrs.context.findComponent!(doir.core.components.types.AbiOverride)(*store, entity)) {
		if (abiOv.abiNamespace == ecrs.registry.invalidEntity) {
			if (!fp.string.concatenate(printer.out_, " | abi=default")) return false;
		} else if (!fp.string.concatenate(printer.out_, " | abi=") || !appendShortEntity(printer, abiOv.abiNamespace)) {
			return false;
		}
	}
	if (const manglerOv = ecrs.context.findComponent!(doir.core.components.types.ManglerOverride)(*store, entity)) {
		if (manglerOv.mode == doir.core.components.types.ManglerMode.unmangled) {
			if (!fp.string.concatenate(printer.out_, " | unmangled")) return false;
		} else if (!fp.string.concatenate(printer.out_, " | mangler=") || !appendShortEntity(printer, manglerOv.mangler)) {
			return false;
		}
	}
	return true;
}

private bool appendDebugMetadataInfo(ref Printer printer, ecrs.registry.EntityId entity) {
	auto store = printer.store;
	if (const sym = ecrs.context.findComponent!(doir.core.components.types.SymbolName)(*store, entity)) {
		const symText = doir.core.strings.text(*printer.strings, sym.value);
		if (symText.length > 0 && !fp.string.append(printer.out_, ` | sym="`, symText, `"`)) return false;
	}
	if (const imported = ecrs.context.findComponent!(doir.core.components.types.ImportedFrom)(*store, entity)) {
		if (!fp.string.concatenate(printer.out_, " | import=") || !appendShortEntity(printer, imported.library)) return false;
	}
	if (const slot = ecrs.context.findComponent!(doir.core.components.types.StaticSlot)(*store, entity)) {
		if (!fp.string.append(printer.out_, " | static=", staticRoleName(slot.role), "(", slot.sizeBytes, "B, align=", slot.alignBytes, "B)"))
			return false;
	}
	return appendDebugOverrideInfo(printer, entity);
}

private bool appendDebugLoweringInfo(ref Printer printer, ecrs.registry.EntityId entity) {
	auto store = printer.store;
	if (const from = ecrs.context.findComponent!(doir.core.components.lowering.LoweredFrom)(*store, entity)) {
		if (!fp.string.concatenate(printer.out_, " | from=") || !appendShortEntity(printer, from.source)) return false;
		if (from.role != doir.core.components.lowering.RegionRole.statement)
			if (!fp.string.append(printer.out_, ":", regionRoleName(from.role))) return false;
	}
	if (const effect = ecrs.context.findComponent!(doir.core.components.lowering.EffectEdge)(*store, entity)) {
		if (!fp.string.append(printer.out_, " | effect=", effectKindName(effect.kind))) return false;
		if (effect.previous != ecrs.registry.invalidEntity)
			if (!fp.string.append(printer.out_, "(prev=#", effect.previous, ")")) return false;
	}
	if (const vreg = ecrs.context.findComponent!(doir.core.components.lowering.VirtualReg)(*store, entity))
		if (!fp.string.append(printer.out_, " | vreg=v", vreg.id)) return false;
	if (const preg = ecrs.context.findComponent!(doir.core.components.lowering.PhysicalReg)(*store, entity)) {
		if (preg.kind == doir.core.components.lowering.PhysicalReg.Kind.spill) {
			if (!fp.string.append(printer.out_, " | reg=spill(", preg.value, ")")) return false;
		} else if (!fp.string.append(printer.out_, " | reg=r", preg.value)) {
			return false;
		}
	}
	if (const span = ecrs.context.findComponent!(doir.core.components.lowering.CodeSpan)(*store, entity))
		if (!fp.string.append(printer.out_, " | span=sec", span.section, "[", span.startOffset, "..", span.endOffset, "]")) return false;
	if (printer.placed !is null) {
		foreach (ref target; fp.dynarray.slice(printer.placed.callTargets)) {
			if (target.call != entity) continue;
			if (!fp.string.concatenate(printer.out_, " | target_sym=") || !appendShortEntity(printer, target.symbol)) return false;
			break;
		}
	}
	return true;
}

private bool appendDebugTypeInfo(ref Printer printer, ecrs.registry.EntityId entity) {
	auto store = printer.store;
	if (const typeOf = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, entity)) {
		if (!fp.string.concatenate(printer.out_, " | type=") || !appendShortEntity(printer, typeOf.type)) return false;
	}
	if (const typeDef = ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(*store, entity)) {
		if (!fp.string.append(printer.out_, " | layout=", typeDef.size, "b/align=", typeDef.alignment, "b")) return false;
		if (typeDef.unique != 0 && !fp.string.append(printer.out_, "/uniq=", typeDef.unique)) return false;
	}
	if (const pointerInfo = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*store, entity)) {
		if (!fp.string.append(printer.out_, " | ", pointerKindName(pointerInfo.kind), "=(") || !appendShortEntity(printer, pointerInfo.pointee)) return false;
		if (pointerInfo.elementCount > 0 && !fp.string.append(printer.out_, ", ", pointerInfo.elementCount)) return false;
		if (!fp.string.concatenate(printer.out_, ")")) return false;
	}
	if (const field = ecrs.context.findComponent!(doir.core.components.types.FieldLayout)(*store, entity))
		if (!fp.string.append(printer.out_, " | offset=", field.offsetBits, "b")) return false;
	return true;
}

private bool appendDebugCallInfo(ref Printer printer, ecrs.registry.EntityId entity) {
	auto store = printer.store;
	if (const resolvedAlias = ecrs.context.findComponent!(doir.core.components.ast.Alias)(*store, entity)) {
		if (!fp.string.concatenate(printer.out_, " | alias=") || !appendShortEntity(printer, resolvedAlias.target)) return false;
	}
	if (const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, entity)) {
		if (!fp.string.concatenate(printer.out_, " | callee=") || !appendShortEntity(printer, call.callee)) return false;
		if (const arguments = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, entity)) {
			if (!fp.string.concatenate(printer.out_, " args=[")) return false;
			foreach (index, argument; fp.dynarray.slice(arguments.related))
				if ((index && !fp.string.concatenate(printer.out_, ", ")) || !appendShortEntity(printer, argument)) return false;
			if (!fp.string.concatenate(printer.out_, "]")) return false;
		}
	}
	return true;
}

private bool appendDebugAnnotation(ref Printer printer, ecrs.registry.EntityId entity) {
	auto store = printer.store;
	if (!fp.string.append(printer.out_, " // #", entity)) return false;
	if (!appendDebugTypeInfo(printer, entity) || !appendDebugFlags(printer, entity) || !appendDebugCallInfo(printer, entity))
		return false;
	if (const folded = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, entity))
		if (!appendDebugComptime(printer, *folded)) return false;
	if (ecrs.context.hasComponent!(doir.core.components.semantics.Runtime)(*store, entity))
		if (!fp.string.concatenate(printer.out_, " | runtime")) return false;
	return appendDebugMetadataInfo(printer, entity) && appendDebugLoweringInfo(printer, entity);
}

private const(doir.core.components.ast.FunctionInputs)* findDebugInputs(ref const ecrs.context.Context store, ecrs.registry.EntityId entity) {
	if (isFunctionTypeEntity(store, entity))
		return ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(store, entity);
	if (const typeOf = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(store, entity)) {
		immutable signature = doir.core.types.through(store, typeOf.type);
		if (isFunctionTypeEntity(store, signature))
			return ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(store, signature);
	}
	return null;
}

private bool appendDebugParamsLine(ref Printer printer, ecrs.registry.EntityId entity) {
	auto store = printer.store;
	const inputs = findDebugInputs(*store, entity);
	if (inputs is null || fp.dynarray.size(inputs.related) == 0) return true;
	if (!appendIndent(printer) || !fp.string.concatenate(printer.out_, "// params: ")) return false;
	foreach (index, parameter; fp.dynarray.slice(inputs.related)) {
		if (index && !fp.string.concatenate(printer.out_, ", ")) return false;
		if (!appendShortEntity(printer, parameter)) return false;
		if (const paramType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, parameter))
			if (!fp.string.concatenate(printer.out_, ":") || !appendShortEntity(printer, paramType.type)) return false;
		if (const vreg = ecrs.context.findComponent!(doir.core.components.lowering.VirtualReg)(*store, parameter))
			if (!fp.string.append(printer.out_, "@v", vreg.id)) return false;
		if (const preg = ecrs.context.findComponent!(doir.core.components.lowering.PhysicalReg)(*store, parameter)) {
			if (preg.kind == doir.core.components.lowering.PhysicalReg.Kind.spill) {
				if (!fp.string.append(printer.out_, "@spill(", preg.value, ")")) return false;
			} else if (!fp.string.append(printer.out_, "@r", preg.value)) {
				return false;
			}
		}
	}
	return fp.string.concatenate(printer.out_, "\n");
}

private bool appendDebugPlaced(ref Printer printer, ref const doir.core.emission.PlacedObject placed) {
	const symbols = fp.dynarray.slice(placed.symbols);
	if (!fp.string.append(printer.out_, "// --- lowered flat-ANF IR (", symbols.length, " symbols) ---\n")) return false;
	foreach (index, ref symbol; symbols) {
		const kindText = symbol.isImported ? "import" : (symbol.entity == placed.entry ? "entry" : (symbol.isExported ? "export" : "local"));
		if (!fp.string.append(printer.out_, "// symbol[", index, "] #", symbol.entity, ` "`, fp.string.slice(symbol.name), `" (`, kindText, ", sec=", symbol.section, " offset=", symbol.offset, " size=", symbol.size))
			return false;
		const libPath = fp.string.slice(symbol.libraryPath);
		if (libPath.length > 0 && !fp.string.append(printer.out_, `, lib="`, libPath, `"`)) return false;
		if (symbol.loweredRoot != ecrs.registry.invalidEntity && !fp.string.append(printer.out_, ", lowered=#", symbol.loweredRoot))
			return false;
		if (!fp.string.concatenate(printer.out_, ")\n")) return false;
		if (symbol.loweredRoot == ecrs.registry.invalidEntity) continue;
		printer.indent = 1;
		immutable ok = appendDebugParamsLine(printer, symbol.loweredRoot)
			&& (!ecrs.context.hasComponent!(doir.core.components.ast.Block)(*printer.store, symbol.loweredRoot)
				|| appendBlock(printer, symbol.loweredRoot));
		printer.indent = 0;
		if (!ok) return false;
	}
	return true;
}

/// Prints the IR block rooted at `root` with inline ECRS debugging annotations (`doir --debug-print`): entity IDs, resolved types and layouts, field offsets, flags, aliases, resolved callees and argument IDs, folded comptime values, runtime markers, symbol/linker metadata, provenance, registers, code spans, and (when `placed` is provided) every placed symbol's lowered flat-ANF IR.
///
/// Params:
///   store = Entity store holding the evaluated IR.
///   strings = Interned string table for `store`.
///   root = Root block entity to print.
///   label = Optional source path or title for the header comment.
///   placed = Optional placed object whose lowered flat-ANF bodies and call targets are appended.
///
/// Returns: Owned annotated IR text, or empty `Nullable` on allocation refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
/// static import doir.core.components.ast;
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import ecrs.registry;
/// static import fp.string;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// auto root = doir.core.builders.createRoot(store);
/// immutable decl = doir.core.builders.pushConstant(root, doir.core.strings.intern(strings, "answer"), doir.core.strings.intern(strings, "std.u8"), doir.core.components.ast.integerConstant(42));
/// assert(decl != ecrs.registry.invalidEntity);
/// auto text = printDebug(store, strings, root.block, "demo.doir").get;
/// scope(exit) fp.string.free(text);
/// assert(fp.string.contains(fp.string.slice(text), "answer : std.u8 = 42 // #"));
/// ---
std.typecons.Nullable!(fp.string.String) printDebug(ref const ecrs.context.Context store, ref const doir.core.strings.Strings strings, ecrs.registry.EntityId root, const(char)[] label = null, const(doir.core.emission.PlacedObject)* placed = null) {
	auto printer = Printer(&store, &strings);
	printer.debugMode = true;
	printer.placed = placed;
	scope(exit) fp.string.free(printer.out_);
	bool ok = label.length > 0
		? fp.string.append(printer.out_, "// --- debug IR: ", label, " (root=#", root, ") ---\n")
		: fp.string.append(printer.out_, "// --- debug IR (root=#", root, ") ---\n");
	if (ok && ecrs.context.hasComponent!(doir.core.components.ast.Block)(store, root))
		ok = appendBlock(printer, root);
	if (ok && placed !is null)
		ok = appendDebugPlaced(printer, *placed);
	if (!ok) return typeof(return).init;
	fp.string.String output = printer.out_;
	printer.out_ = fp.string.String.init;
	return typeof(return)(output);
}

private bool symbolMatchesFilter(ref const ecrs.context.Context store, ref const doir.core.strings.Strings strings, ref const doir.core.emission.PlacedSymbol symbol, const(char)[] filter) {
	if (filter.length == 0) return true;
	if (fp.string.slice(symbol.name) == filter) return true;
	if (const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(store, symbol.entity))
		if (doir.core.strings.text(strings, named.value) == filter) return true;
	return false;
}

private bool appendEmittedSymbol(ref Printer printer, ref const doir.core.emission.PlacedObject placed, ref const doir.core.emission.PlacedSymbol symbol) {
	const nameSlice = fp.string.slice(symbol.name);
	const kindText = symbol.entity == placed.entry ? "entry" : (symbol.isExported ? "export" : "local");
	if (!fp.string.append(printer.out_, "// emitted IR: ", nameSlice.length > 0 ? nameSlice : "_anonymous", " (", kindText, ")\n"))
		return false;
	if (symbol.isExported && !tokens(printer, "export")) return false;
	if (nameSlice.length > 0) {
		if (isPlainIdentifier(nameSlice)) {
			if (!tokens(printer, nameSlice)) return false;
		} else if (!space(printer) || !fp.string.concatenate(printer.out_, `%"`) || !appendEscaped(printer.out_, nameSlice) || !fp.string.concatenate(printer.out_, `"`)) {
			return false;
		}
	} else if (!tokens(printer, "_")) {
		return false;
	}
	if (!tokens(printer, ":")) return false;
	if (isFunctionTypeEntity(*printer.store, symbol.loweredRoot)) {
		if (!appendFunctionType(printer, symbol.loweredRoot)) return false;
	} else if (!tokens(printer, "() -> void")) {
		return false;
	}
	if (!tokens(printer, "= {\n")) return false;
	printer.indent = 1;
	immutable ok = !ecrs.context.hasComponent!(doir.core.components.ast.Block)(*printer.store, symbol.loweredRoot)
		|| appendBlock(printer, symbol.loweredRoot);
	printer.indent = 0;
	return ok && fp.string.concatenate(printer.out_, "}\n");
}

/// Prints post-comptime, post-specialization, post-lowering flat-ANF IR as readable DOIR (`doir --emit-ir [symbol]`).
/// When `symbolFilter` is non-empty, only lowered symbols matching `symbolFilter` (by placed name or declaration name) are printed; `matchedCount` receives the number of emitted symbols.
///
/// Params:
///   store = Entity store holding the lowered IR.
///   strings = Interned string table for `store`.
///   placed = Placed object containing lowered symbols and their flat-ANF roots.
///   symbolFilter = Optional symbol name filter (empty prints all lowered functions).
///   matchedCount = Optional counter receiving how many lowered symbols matched.
///
/// Returns: Owned readable DOIR IR text, or empty `Nullable` on allocation refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
/// static import doir.core.emission;
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import fp.dynarray;
/// static import fp.string;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// auto root = doir.core.builders.createRoot(store);
/// doir.core.emission.PlacedObject placed;
/// scope(exit) doir.core.emission.free(placed);
/// doir.core.emission.PlacedSymbol sym;
/// sym.entity = root.block;
/// sym.loweredRoot = root.block;
/// sym.name = fp.string.clone("demo").get;
/// assert(fp.dynarray.pushBack(placed.symbols, sym));
/// size_t count = 0;
/// auto text = printEmittedIr(store, strings, placed, "demo", &count).get;
/// scope(exit) fp.string.free(text);
/// assert(count == 1);
/// assert(fp.string.contains(fp.string.slice(text), "demo : () -> void = {"));
/// ---
std.typecons.Nullable!(fp.string.String) printEmittedIr(ref const ecrs.context.Context store, ref const doir.core.strings.Strings strings, ref const doir.core.emission.PlacedObject placed, const(char)[] symbolFilter = null, size_t* matchedCount = null) {
	auto printer = Printer(&store, &strings);
	printer.emitIr = true;
	printer.placed = &placed;
	scope(exit) fp.string.free(printer.out_);
	size_t matched = 0;
	foreach (ref symbol; fp.dynarray.slice(placed.symbols)) {
		if (symbol.isImported || symbol.loweredRoot == ecrs.registry.invalidEntity) continue;
		if (!symbolMatchesFilter(store, strings, symbol, symbolFilter)) continue;
		if (matched > 0 && !fp.string.concatenate(printer.out_, "\n")) return typeof(return).init;
		if (!appendEmittedSymbol(printer, placed, symbol)) return typeof(return).init;
		++matched;
	}
	if (matchedCount !is null) *matchedCount = matched;
	fp.string.String output = printer.out_;
	printer.out_ = fp.string.String.init;
	return typeof(return)(output);
}


version(unittest) {
	static import doir.core.builders;
	static import doir.core.testing;
	static import doir.query;
	static import doir.source;
	static import fp.pointer;

	// Commits `text` as a new file and prints its root, which it sets `root` to.
	private fp.string.String reprint(ref doir.query.QueryEngine engine, ref doir.core.strings.Strings strings, const(char)[] path, const(char)[] text, out ecrs.registry.EntityId root) {
		immutable file = doir.source.addFile(engine, strings, path);
		assert(file != ecrs.registry.invalidEntity, "file != ecrs.registry.invalidEntity");
		assert(doir.source.commit(engine, strings, file, text) == 0, "doir.source.commit(engine, strings, file, text) == 0");
		root = doir.source.rootOf(engine, file);
		return print(*engine.store, strings, root).get;
	}
}

@system unittest { // spelling: plain names, escapes, floats
	assert(isPlain("std.u8"), "isPlain(\"std.u8\")");
	assert(isPlain("%x"), "isPlain(\"%x\")");
	assert(isPlain("α"), "isPlain(\"α\")");
	assert(isPlain("exported"), "isPlain(\"exported\")");
	assert(isPlain("_x"), "isPlain(\"_x\")");
	assert(isPlain("_"), "isPlain(\"_\")");
	assert(!isPlain(""), "!isPlain(\"\")");
	assert(!isPlain("a b"), "!isPlain(\"a b\")");
	assert(!isPlain("1x"), "!isPlain(\"1x\")");
	assert(!isPlain("export"), "!isPlain(\"export\")");
	assert(!isPlain("export.x"), "!isPlain(\"export.x\")");
	assert(!isPlain(".x"), "!isPlain(\".x\")");
	assert(!isPlain("\xC3"), "!isPlain(\"\\xC3\")");

	fp.string.String state;
	scope(exit) fp.string.free(state);
	assert(appendEscaped(state, "a\"\\\n\x01é\x80A\x80g\t\r\a\b\f\v"), "appendEscaped(s, \"a\\\"\\\\\\n\\x01é\\x80A\\x80g\\t\\r\\a\\b\\f\\v\")");
	assert(fp.string.slice(state) == `a\"\\\n\u0001é\x80\u0041\x80g\t\r\a\b\f\v`, "fp.string.slice(s) == `a\\\"\\\\\\n\\u0001é\\x80\\u0041\\x80g\\t\\r\\...");

	fp.string.String fileEntity;
	scope(exit) fp.string.free(fileEntity);
	assert(appendFloat(fileEntity, 2.5), "appendFloat(f, 2.5)");
	assert(appendFloat(fileEntity, 3), "appendFloat(f, 3)");
	assert(appendFloat(fileEntity, 0.1), "appendFloat(f, 0.1)");
	assert(appendFloat(fileEntity, 1e-300), "appendFloat(f, 1e-300)");
	assert(fp.string.slice(fileEntity) == "2.53.00.11e-300", "fp.string.slice(f) == \"2.53.00.11e-300\"");
	// An infinity prints as a literal, not as `inf`, which lexes as a name, and reads back as itself.
	fp.string.free(fileEntity);
	assert(appendFloat(fileEntity, double.infinity), "appendFloat(f, double.infinity)");
	assert(fp.string.slice(fileEntity) == infinityLiteral, "fp.string.slice(f) == infinityLiteral");
	assert(fp.string.numbers.parseFloat(fp.string.slice(fileEntity)).get.value == double.infinity, "fp.string.numbers.parseFloat(fp.string.slice(f)).get.valu...");
}

@system unittest { // every declaration form prints as written and reparses to the same text
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto engine = doir.query.create(store);
	scope(exit) doir.query.free(engine);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);

	immutable source = "// a comment the printer drops\n"
		~ "export six : std.u8 = 0x6 <\"gen.doir\":3-4:5>\n"
		~ "w : f64 = 2.50; whole : f64 = 3.; tiny : f64 = 1e-300; huge : f64 = 2e400\n"
		~ "neg : i32 = -42; negf : f64 = -2.5\n"
		~ "s : p = \"a\\tb\\x80\\x41\\u00e9\\\"\" ; r : p = \"\"\"raw \"quoted\"\"\"\" ; c : u32 = 'é'\n"
		~ "_ : T\n"
		~ "blk : block = {\n\tinner : T = tail f(x, %\"y z\")\n\t_ : _ = std.block_result(std.nothing) <g.doir:1:2-9>\n}\n"
		~ "vec : type = { x : f32 ; y : f32 ; }\n"
		~ "add_t : type = (a: T, b: deduced type, c: T = 5, d: T = y, e: f64 = 1e999, n: f64 = -1e999) -> T\n"
		~ "f : (g: (x: T) -> U, _: V) -> (c: U) -> V\n"
		~ "color : alias = vec\n"
		~ "math : namespace = { pi : f64 = 3.14159 ; }\nmath : namespace = {}\n"
		~ "%\"a b\" : %\"type\" = {}\n%\"_\" : %\"alias\" = q\n%\"export.x\" : %\"deduced type\" = %\"namespace\"\n"
		~ "empty : () = flatten g()\n";
	immutable expected = "export six : std.u8 = 6 <\"gen.doir\":3-4:5>\n"
		~ "w : f64 = 2.5\nwhole : f64 = 3.0\ntiny : f64 = 1e-300\nhuge : f64 = std.numbers.infinity(f64)\n"
		~ "neg : i32 = -42\nnegf : f64 = -2.5\n"
		~ "s : p = \"a\\tb\\x80\\u0041é\\\"\"\nr : p = \"raw \\\"quoted\\\"\"\nc : u32 = 233\n"
		~ "_ : T\n"
		~ "blk : block = {\n\tinner : T = tail f(x, %\"y z\")\n\t_ : _ = std.block_result(std.nothing) <\"g.doir\":1:2-9>\n}\n"
		~ "vec : type = {\n\tx : f32\n\ty : f32\n}\n"
		~ "add_t : type = (a: T, b: deduced type, c: T = 5, d: T = y, e: f64 = 1e999, n: f64 = -1e999) -> T\n"
		~ "f : (g: (x: T) -> U, _: V) -> (c: U) -> V\n"
		~ "color : alias = vec\n"
		~ "math : namespace = {\n\tpi : f64 = 3.14159\n}\nmath : namespace = {\n}\n"
		~ "%\"a b\" : %\"type\" = {\n}\n%\"_\" : %\"alias\" = q\n%\"export.x\" : %\"deduced type\" = namespace\n"
		~ "empty : () = flatten g()\n";

	ecrs.registry.EntityId firstRoot, secondRoot;
	auto first = reprint(engine, strings, "a.doir", source, firstRoot);
	scope(exit) fp.string.free(first);
	assert(fp.string.slice(first) == expected, "fp.string.slice(first) == expected");
	auto second = reprint(engine, strings, "b.doir", fp.string.slice(first), secondRoot);
	scope(exit) fp.string.free(second);
	assert(fp.string.slice(second) == expected, "fp.string.slice(second) == expected");

	// The reparse built the same entities, not just the same text: `%"type"` stayed a block, `%"alias"` a reference, bytes and floats kept their values.
	const reparsed = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(store, secondRoot).related);
	assert(reparsed.length == 22, "reparsed.length == 22");
	assert(ecrs.context.getComponent!(doir.core.components.ast.ConstantVal)(store, reparsed[3]).floatValue == 1e-300, "ecrs.context.getComponent!(doir.core.components.ast.Const...");
	assert(!ecrs.context.hasComponent!(doir.core.components.ast.ConstantVal)(store, reparsed[4]), "!ecrs.context.hasComponent!(doir.core.components.ast.Cons...");
	assert(ecrs.context.hasComponent!(doir.core.components.ast.LookupCall)(store, reparsed[4]), "ecrs.context.hasComponent!(doir.core.components.ast.Looku...");
	assert(ecrs.context.getComponent!(doir.core.components.ast.ConstantVal)(store, reparsed[5]).kind == doir.core.components.ast.ConstantVal.Kind.negativeInteger, "ecrs.context.getComponent!(doir.core.components.ast.Const...");
	assert(ecrs.context.getComponent!(doir.core.components.ast.ConstantVal)(store, reparsed[6]).floatValue == -2.5, "ecrs.context.getComponent!(doir.core.components.ast.Const...");
	assert(doir.core.strings.text(strings, ecrs.context.getComponent!(doir.core.components.ast.ConstantVal)(store, reparsed[7]).bytesValue) == "a\tb\x80Aé\"", "doir.core.strings.text(strings, ecrs.context.getComponent...");
	assert(ecrs.context.getComponent!(doir.core.components.ast.Flags)(store, reparsed[0]).flags == (doir.core.components.ast.Flags.Comptime | doir.core.components.ast.Flags.Export), "ecrs.context.getComponent!(doir.core.components.ast.Flags...");
	assert(ecrs.context.hasComponent!(doir.core.components.ast.Block)(store, reparsed[18]), "ecrs.context.hasComponent!(doir.core.components.ast.Block...");
	assert(!ecrs.context.hasComponent!(doir.core.components.ast.TypeDefinition)(store, reparsed[18]), "!ecrs.context.hasComponent!(doir.core.components.ast.Type...");
	assert(ecrs.context.hasComponent!(doir.core.components.ast.LookupValue)(store, reparsed[19]), "ecrs.context.hasComponent!(doir.core.components.ast.Looku...");
	assert(!ecrs.context.hasComponent!(doir.core.components.ast.LookupAlias)(store, reparsed[19]), "!ecrs.context.hasComponent!(doir.core.components.ast.Look...");
	assert(doir.core.strings.text(strings, ecrs.context.getComponent!(doir.core.components.ast.Name)(store, reparsed[19]).value) == "_", "doir.core.strings.text(strings, ecrs.context.getComponent...");

	// A refused allocation returns null and leaves no text.
	for (size_t count = 0;; ++count) {
		assert(count < 1000, "n < 1000");
		auto previous = fp.testing.limitAllocations(count);
		auto printed = print(store, strings, firstRoot);
		fp.testing.restoreAllocator(previous);
		if (printed.isNull) continue;
		scope(exit) fp.string.free(printed.get);
		assert(fp.string.slice(printed.get) == expected, "fp.string.slice(printed.get) == expected");
		break;
	}
}

@system unittest { // a NaN, which no literal spells, prints as the N-Limits call on its declaration's type and reparses as that call
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto engine = doir.query.create(store);
	scope(exit) doir.query.free(engine);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);

	auto root = doir.core.builders.createRoot(store);
	immutable f64 = doir.core.strings.intern(strings, "f64");
	assert(doir.core.builders.pushConstant(root, doir.core.strings.intern(strings, "nan"), f64, doir.core.components.ast.floatConstant(double.nan)) != ecrs.registry.invalidEntity, "doir.core.builders.pushConstant(root, doir.core.strings.i...");
	immutable function_ = doir.core.builders.pushFunctionType(root, doir.core.strings.intern(strings, "g"), doir.core.strings.intern(strings, "type"));
	immutable parameter = doir.core.builders.pushParameter(store, function_, doir.core.strings.intern(strings, "x"), f64);
	assert(function_ != ecrs.registry.invalidEntity, "function_ != ecrs.registry.invalidEntity");
	assert(parameter != ecrs.registry.invalidEntity, "parameter != ecrs.registry.invalidEntity");
	assert(doir.core.builders.setDefault(store, parameter, doir.core.components.ast.floatConstant(double.nan)), "doir.core.builders.setDefault(store, parameter, doir.core...");
	auto text = print(store, strings, root.block).get;
	scope(exit) fp.string.free(text);
	// A parameter default cannot be a call, so that NaN has no spelling that parses.
	assert(fp.string.slice(text) == "nan : f64 = std.numbers.not_a_number(f64)\ng : type = (x: f64 = std.numbers.not_a_number(f64))\n", "fp.string.slice(text) == \"nan : f64 = std.numbers.not_a_n...");

	ecrs.registry.EntityId reparsedRoot;
	auto again = reprint(engine, strings, "nan.doir", "nan : f64 = std.numbers.not_a_number(f64)\n", reparsedRoot);
	scope(exit) fp.string.free(again);
	assert(fp.string.slice(again) == "nan : f64 = std.numbers.not_a_number(f64)\n", "fp.string.slice(again) == \"nan : f64 = std.numbers.not_a_...");
	immutable call = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, reparsedRoot).related[0];
	assert(doir.core.strings.text(strings, ecrs.context.getComponent!(doir.core.components.ast.LookupCall)(store, call).name) == "std.numbers.not_a_number", "doir.core.strings.text(strings, ecrs.context.getComponent...");
}

@system unittest { // printDebug annotates entity IDs, types, layouts, comptime values, lowered IR, and handles refusal
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);

	auto root = doir.core.builders.createRoot(store);
	immutable typeU64 = ecrs.context.addEntity(store);
	assert(ecrs.context.setComponent!(doir.core.components.ast.Name)(store, typeU64, doir.core.components.ast.Name(doir.core.strings.intern(strings, "u64"))), "sets u64 name");
	assert(ecrs.context.setComponent!(doir.core.components.ast.TypeDefinition)(store, typeU64, doir.core.components.ast.TypeDefinition(64, 64, 0)), "sets u64 layout");
	assert(ecrs.context.setComponent!(doir.core.components.ast.Flags)(store, typeU64, doir.core.components.ast.Flags(doir.core.components.ast.Flags.Integer)), "sets u64 flags");

	immutable answer = doir.core.builders.pushConstant(root, doir.core.strings.intern(strings, "answer"), doir.core.strings.intern(strings, "u64"), doir.core.components.ast.integerConstant(42));
	assert(ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(store, answer, doir.core.components.ast.TypeOf([typeU64])), "sets answer type");
	assert(ecrs.context.setComponent!(doir.core.components.semantics.Comptime)(store, answer, doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], 42, doir.core.components.semantics.ComptimeKind.integer)), "sets answer comptime value");
	assert(ecrs.context.setComponent!(doir.core.components.lowering.PhysicalReg)(store, answer, doir.core.components.lowering.PhysicalReg(3, doir.core.components.lowering.PhysicalReg.Kind.register)), "sets answer physical register");

	// Build a minimal lowered flat-ANF symbol inside a PlacedObject.
	immutable loweredRoot = ecrs.context.addEntity(store);
	immutable loweredStmt = ecrs.context.addEntity(store);
	assert(ecrs.context.setComponent!(doir.core.components.ast.Name)(store, loweredStmt, doir.core.components.ast.Name(doir.core.strings.intern(strings, "t0"))), "sets lowered statement name");
	assert(ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(store, loweredStmt, doir.core.components.ast.TypeOf([typeU64])), "sets lowered statement type");
	assert(ecrs.context.setComponent!(doir.core.components.lowering.LoweredFrom)(store, loweredStmt, doir.core.components.lowering.LoweredFrom([answer], doir.core.components.lowering.RegionRole.statement)), "sets lowered provenance");
	assert(ecrs.context.setComponent!(doir.core.components.lowering.CodeSpan)(store, loweredStmt, doir.core.components.lowering.CodeSpan(0, 4, 12)), "sets lowered code span");
	doir.core.components.ast.Block loweredBlock;
	assert(fp.dynarray.pushBack(loweredBlock.related, loweredStmt), "appends lowered statement");
	assert(ecrs.context.setComponent!(doir.core.components.ast.Block)(store, loweredRoot, loweredBlock), "attaches lowered block");

	doir.core.emission.PlacedObject placed;
	scope(exit) doir.core.emission.free(placed);
	placed.entry = answer;
	doir.core.emission.PlacedSymbol symbol;
	symbol.entity = answer;
	symbol.loweredRoot = loweredRoot;
	symbol.name = fp.string.clone("entry").get;
	symbol.size = 16;
	assert(fp.dynarray.pushBack(placed.symbols, symbol), "pushes placed symbol");

	auto text = printDebug(store, strings, root.block, "demo.doir", &placed).get;
	scope(exit) fp.string.free(text);
	const slice = fp.string.slice(text);
	assert(fp.string.contains(slice, "// --- debug IR: demo.doir (root=#"), "includes header comment");
	assert(fp.string.contains(slice, "answer : u64 = 42 // #"), "annotates constant declaration");
	assert(fp.string.contains(slice, "type=#"), "shows resolved type entity");
	assert(fp.string.contains(slice, "comptime=42"), "shows folded comptime value");
	assert(fp.string.contains(slice, "reg=r3"), "shows physical register");
	assert(fp.string.contains(slice, "// --- lowered flat-ANF IR (1 symbols) ---"), "includes lowered flat-ANF section");
	assert(fp.string.contains(slice, "span=sec0[4..12]"), "shows code span on lowered statement");
	assert(fp.string.contains(slice, "from=#"), "shows provenance on lowered statement");

	// Allocation refusal returns null cleanly without leaking.
	for (size_t count = 0;; ++count) {
		assert(count < 500, "printDebug refusal loop bounded");
		auto previous = fp.testing.limitAllocations(count);
		auto attempt = printDebug(store, strings, root.block, "demo.doir", &placed);
		fp.testing.restoreAllocator(previous);
		if (attempt.isNull) continue;
		scope(exit) fp.string.free(attempt.get);
		assert(fp.string.slice(attempt.get) == slice, "printDebug output matches after refusal retries");
		break;
	}
}
