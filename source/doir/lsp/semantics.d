/// What the compiler says of a declaration, for the language server (`roadmap.md` Phase 7e): the open document is built as a program (`doir.build`), and the declaration is found in that build by where it starts.
/// Its type is the one the core evaluated, deduced ones included, and a type's modifiers are those it carries at the hovered line, before the comptime below it has run (`L-Freeze`, `C-Order`).
/// The build is made per request, beside the server's own store, which stays syntax only.
///
/// Examples:
/// ---
/// static import fp.string;
/// fp.string.String names;
/// scope(exit) fp.string.free(names);
/// assert(appendModifiers(0, names));
/// assert(fp.string.slice(names) == "none");
/// ---
module doir.lsp.semantics;

static import doir.build;
static import doir.core.components.ast;
static import doir.core.components.semantics;
static import doir.core.components.source;
static import doir.core.evaluation;
static import doir.core.folding;
static import doir.core.locations;
static import doir.core.positions;
static import doir.core.resolution;
static import doir.core.strings;
static import doir.core.types;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.string;

@nogc nothrow:

/// The modifiers `std.types` sets on a type that hover names, each flag with the `std.types` function that sets it.
static immutable uint[8] modifierFlags = [doir.core.components.ast.Flags.AlwaysComptime, doir.core.components.ast.Flags.NeverComptime, doir.core.components.ast.Flags.Inline, doir.core.components.ast.Flags.NeverInline, doir.core.components.ast.Flags.Pure, doir.core.components.ast.Flags.Tail, doir.core.components.ast.Flags.SharedBody, doir.core.components.ast.Flags.Packed];

/// The names of `modifierFlags`, in the same order.
static immutable string[8] modifierNamesOf = ["always_comptime", "never_comptime", "always_inline", "never_inline", "pure", "tail", "share_body_across_values", "packed"];

/// Appends the modifiers of `flags` that hover names to `out_`, joined by `, `, or `none`.
///
/// Params:
///   flags = A type's flags.
///   out_ = Where they go.
///
/// Returns: False if an allocation was refused.
/// Examples:
/// ---
/// static import doir.core.components.ast;
/// static import fp.string;
/// fp.string.String names;
/// scope(exit) fp.string.free(names);
/// assert(appendModifiers(doir.core.components.ast.Flags.NeverComptime | doir.core.components.ast.Flags.Pure, names));
/// assert(fp.string.slice(names) == "never_comptime, pure");
/// ---
bool appendModifiers(uint flags, ref fp.string.String out_) {
	bool first = true;
	foreach (i, flag; modifierFlags) {
		if ((flags & flag) == 0) continue;
		if (!fp.string.append(out_, first ? "" : ", ", modifierNamesOf[i])) return false;
		first = false;
	}
	return !first || fp.string.append(out_, "none");
}

/// Builds `text` as the program at `path`, with `standard.doir` and `reference/` from `prelude`, and appends to `out_` what the build says of the declaration starting at byte `start`: its type, a type's modifiers at the line holding byte `at`, and its comptime value.
/// Appends nothing if the build cannot find the declaration.
///
/// Params:
///   prelude = Where `standard.doir` and `reference/` are.
///   path = The document's path.
///   text = The document's text.
///   start = Where the declaration starts.
///   at = The byte hovered, whose line's comptime state a type's modifiers are read at.
///   out_ = Where the Markdown goes.
///
/// Returns: False if an allocation was refused.
/// Examples:
/// ---
/// static import fp.string;
/// fp.string.String described;
/// scope(exit) fp.string.free(described);
/// assert(describe(doir.build.Prelude.init, "t.doir", "x : T = 1\n", 0, 0, described));
/// ---
bool describe(const doir.build.Prelude prelude, const(char)[] path, const(char)[] text, size_t start, size_t at, ref fp.string.String out_) {
	doir.build.Build build;
	scope(exit) doir.build.free(build);
	if (!doir.build.open(build, prelude, path, text, doir.build.Role.program)) return false;
	if (doir.build.evaluate(build) == doir.build.Outcome.refused) return false;
	immutable declaration = startingAt(build, build.subject, start);
	if (declaration == ecrs.registry.invalidEntity) return true;
	auto evaluation = &build.semantics.evaluation;
	auto store = &build.store;
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, declaration);
	if (declared is null) return true;
	immutable type = doir.core.types.through(*store, declared.type);
	if (!fp.string.append(out_, "\n\n---\n\ntype: `", nameOf(build, type), "`")) return false;
	// A binding of `type` stands for the type it names, whose modifiers are those set above the hovered line.
	immutable named = doir.core.types.through(*store, declaration);
	if (type == doir.core.resolution.builtinNamed(*evaluation, "type") && doir.core.types.shapeOf(*store, named) != doir.core.types.Shape.none) {
		immutable flags = doir.core.types.flagsAt(*evaluation, named, positionAt(build, at));
		if (!fp.string.append(out_, "\n\nmodifiers here: ") || !appendModifiers(flags, out_)) return false;
	}
	const folded = doir.core.folding.valueOf(*evaluation, declaration);
	if (folded.isNull || folded.get.kind != doir.core.components.semantics.ComptimeKind.integer) return true;
	return fp.string.append(out_, "\n\nvalue: `", folded.get.bits, "`");
}


// --- helpers -----------------------------------------------------------------

// The name of `type`, or a phrase for one with none.
private const(char)[] nameOf(ref doir.build.Build build, ecrs.registry.EntityId type) {
	const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(build.store, type);
	return named is null ? "an unnamed type" : doir.core.strings.text(build.strings, named.value);
}

// The declaration of `root`'s file whose text starts at byte `start`, at any depth; invalid if none does.
// bounded: the file's nesting, which `IL-Nest` limits
private ecrs.registry.EntityId startingAt(ref doir.build.Build build, ecrs.registry.EntityId parent, size_t start) {
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(build.store, parent);
	if (block is null) return ecrs.registry.invalidEntity;
	foreach (entry; fp.dynarray.slice(block.related)) {
		const range = doir.core.locations.rootRange(build.store, entry);
		if (range.isNull || range.get.root != build.subject || range.get.start > start || range.get.end <= start) continue;
		if (range.get.start == start) return entry;
		return startingAt(build, entry, start);
	}
	return ecrs.registry.invalidEntity;
}

// The lexical position of the innermost declaration holding byte `at`, or the end of the file if none does.
private doir.core.positions.Position positionAt(ref doir.build.Build build, size_t at) {
	auto position = doir.core.positions.end;
	ecrs.registry.EntityId parent = build.subject;
	foreach (depth; 0 .. doir.core.locations.maxClimb) {
		const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(build.store, parent);
		if (block is null) break;
		ecrs.registry.EntityId inner = ecrs.registry.invalidEntity;
		foreach (entry; fp.dynarray.slice(block.related)) {
			const range = doir.core.locations.rootRange(build.store, entry);
			if (range.isNull || range.get.root != build.subject || range.get.start > at || range.get.end <= at) continue;
			inner = entry;
			break;
		}
		if (inner == ecrs.registry.invalidEntity) break;
		const key = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(build.store, inner);
		if (key !is null) position = key.at;
		parent = inner;
	}
	return position;
}
