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
static import doir.core.components.semantics;
static import doir.core.components.source;
static import doir.core.components.types;
static import doir.core.modules;
static import doir.core.strings;
static import doir.core.syntax.lexer;
static import doir.core.syntax.parser;
static import doir.core.syntax.tables;
static import doir.core.types;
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

// Whether `name` lexes as a plain `Identifier` that `doir.core.syntax.parser.nameOf` reads back as itself, so it needs no `%"..."`.
private bool isPlain(const(char)[] name) {
	if (name.length == 0) return false;
	foreach (keyword; doir.core.syntax.tables.keywords) {
		if (name.length < keyword.length || name[0 .. keyword.length] != keyword) continue;
		size_t after = keyword.length;
		if (after == name.length) return false;
		immutable next = fp.string.utf.decode(name, after);
		if (!next.valid || !doir.core.syntax.lexer.isIdentifierContinue(next.codepoint)) return false;
	}
	size_t i = 0;
	immutable first = fp.string.utf.decode(name, i);
	if (!first.valid || (first.codepoint != '%' && !doir.core.syntax.lexer.isIdentifierStart(first.codepoint))) return false;
	while (i < name.length) {
		immutable character = fp.string.utf.decode(name, i);
		if (!character.valid || (character.codepoint != '.' && !doir.core.syntax.lexer.isIdentifierContinue(character.codepoint))) return false;
	}
	assert(lexesAs(name, doir.core.syntax.lexer.TokenKind.identifier), "a plain name the lexer does not read as one identifier");
	return true;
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
}

// Starts a token: a space after the last one on its line, unless it is attached.
private bool space(ref Printer printer) {
	immutable count = fp.string.size(printer.out_);
	immutable separate = count && printer.out_[count - 1] != '\n' && !printer.attached;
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

// A declaration's or parameter's own name, where a bare `_` spells none.
private bool appendOwnName(ref Printer printer, ecrs.registry.EntityId entity) {
	auto name = ecrs.context.findComponent!(doir.core.components.ast.Name)(*printer.store, entity);
	return name is null ? tokens(printer, "_") : appendName(printer, name.value, doir.core.strings.text(*printer.strings, name.value) == "_");
}

// The value of `typed`, a declaration or, if `parameter`, a parameter default, whose written type a NaN or an infinity's `N-Limits` call names.
private bool appendConstant(ref Printer printer, ecrs.registry.EntityId typed, bool parameter, ref const doir.core.components.ast.ConstantVal value) {
	if (!space(printer)) return false;
	final switch (value.kind) {
		case doir.core.components.ast.ConstantVal.Kind.integer:
			return fp.string.append(printer.out_, value.integerValue);
		case doir.core.components.ast.ConstantVal.Kind.negativeInteger:
			return fp.string.append(printer.out_, "-") && fp.string.append(printer.out_, 0 - value.integerValue);
		case doir.core.components.ast.ConstantVal.Kind.float_:
			immutable notANumber = value.floatValue != value.floatValue;
			if (!notANumber && (parameter || value.floatValue != double.infinity)) return appendFloat(printer.out_, value.floatValue);
			if (!fp.string.concatenate(printer.out_, notANumber ? "std.numbers.not_a_number" : "std.numbers.infinity")) return false;
			printer.attached = true;
			return tokens(printer, "(") && appendType(printer, typed, parameter) && tokens(printer, ")");
		case doir.core.components.ast.ConstantVal.Kind.bytes:
			return fp.string.concatenate(printer.out_, `"`) && appendEscaped(printer.out_, doir.core.strings.text(*printer.strings, value.bytesValue)) && fp.string.concatenate(printer.out_, `"`);
	}
}

// A parameter's `deduced type` is the interned `deducedTypeName`, which only a parameter may spell bare (`D-Deduce`).
private bool appendType(ref Printer printer, ecrs.registry.EntityId entity, bool parameter, bool quote = false) {
	if (auto lookup = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(*printer.store, entity)) {
		if (parameter && doir.core.strings.text(*printer.strings, lookup.name) == doir.core.components.ast.deducedTypeName) return tokens(printer, "deduced type");
		return appendName(printer, lookup.name, quote);
	}
	auto typeOf = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*printer.store, entity);
	if (typeOf is null && printer.humanize) return tokens(printer, "_");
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
	foreach (i, entry; fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(*printer.store, functionType).related)) {
		if (i && !tokens(printer, ",")) return false;
		if (!appendOwnName(printer, entry) || !tokens(printer, ":") || !appendType(printer, entry, true)) return false;
		if (auto constant = ecrs.context.findComponent!(doir.core.components.ast.ConstantVal)(*printer.store, entry)) {
			if (!tokens(printer, "=") || !appendConstant(printer, entry, true, *constant)) return false;
		} else if (auto value = ecrs.context.findComponent!(doir.core.components.ast.LookupValue)(*printer.store, entry))
			if (!tokens(printer, "=") || !appendName(printer, value.name)) return false;
	}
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
		case doir.core.components.semantics.ComptimeKind.float_:
			double asDouble;
			asDouble = *cast(const(double)*) &value.bits;
			if (asDouble != asDouble) return tokens(printer, "std.numbers.not_a_number(std.numbers.f64)");
			return space(printer) && appendFloat(printer.out_, asDouble);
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
	if (const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*printer.store, entity))
		foreach (i, argument; fp.dynarray.slice(inputs.related))
			if ((i && !tokens(printer, ",")) || !appendResolvedEntity(printer, argument)) return false;
	return tokens(printer, ")");
}

private bool appendHumanizedFallbackValue(ref Printer printer, ecrs.registry.EntityId entity) {
	if (!printer.humanize || ecrs.context.hasComponent!(doir.core.components.semantics.LazyBody)(*printer.store, entity))
		return true;
	const folded = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*printer.store, entity);
	if (folded is null) return true;
	if (folded.kind == doir.core.components.semantics.ComptimeKind.integer
		|| folded.kind == doir.core.components.semantics.ComptimeKind.float_
		|| folded.kind == doir.core.components.semantics.ComptimeKind.bytes)
		return appendHumanizedComptime(printer, *folded);
	return true;
}

private bool appendDeclarationValue(ref Printer printer, ecrs.registry.EntityId entity, ulong set, const(doir.core.components.ast.Block)* block, const(doir.core.components.ast.LookupValue)* reference) {
	auto store = printer.store;
	if (block !is null) {
		if (isHumanizedFunctionBodyOmitted(printer, entity, set)) return true;
		return tokens(printer, "= {\n") && appendBlock(printer, entity) && fp.string.concatenate(printer.out_, "}");
	}
	if (auto constant = ecrs.context.findComponent!(doir.core.components.ast.ConstantVal)(*store, entity))
		return tokens(printer, "=") && appendConstant(printer, entity, false, *constant);
	if (auto callee = ecrs.context.findComponent!(doir.core.components.ast.LookupCall)(*store, entity)) {
		const prefix = callPrefixOf(set);
		if (!tokens(printer, "=") || (prefix.length && !tokens(printer, prefix)) || !appendName(printer, callee.name)) return false;
		printer.attached = true;
		if (!tokens(printer, "(")) return false;
		foreach (i, argument; fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.LookupFunctionInputs)(*store, entity).names))
			if ((i && !tokens(printer, ",")) || !appendName(printer, argument)) return false;
		return tokens(printer, ")");
	}
	if (printer.humanize)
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
	const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*store, entity);
	immutable set = flags is null ? doir.core.components.ast.Flags.None : flags.flags;
	if ((set & doir.core.components.ast.Flags.Export) && !tokens(printer, "export")) return false;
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
	if (!appendFrozenModifiersComment(printer, entity)) return false;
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

/// Prints a loaded `.bin.doir` module block (`root`) as human-readable formatted `.doir` source with module metadata comments (`doir module --humanize`).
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
