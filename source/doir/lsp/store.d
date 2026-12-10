/// What the language server's features ask of the store (`roadmap.md` Phase 3): the declarations at a position, found through each block's `SourceSpan`s, and what a name read there resolves to.
module doir.lsp.store;

static import doir.core.components.ast;
static import doir.core.components.source;
static import doir.core.strings;
static import doir.core.syntax.lexer;
static import doir.lsp.session;
static import doir.names;
static import doir.source;
static import ecrs.context;
static import ecrs.registry;
static import fp.algorithms;
static import fp.dynarray;
static import fp.pointer;
static import fp.rope;
static import fp.string;

@nogc nothrow:


// --- the tree ----------------------------------------------------------------

/// A declaration found in the tree, with its absolute span; `entity` is `ecrs.registry.invalidEntity` when none was.
package(doir) struct Found {
	ecrs.registry.EntityId entity; ///
	size_t start, end; ///
}

/// The children of block `entity`, or none if it is not a block.
///
/// Examples:
/// ---
/// doir.lsp.session.Fixture fixture;
/// assert(doir.lsp.session.open(fixture, "x : T = 1\ny : T = 2\n"));
/// scope(exit) doir.lsp.session.free(fixture);
/// assert(childrenOf(fixture.session, doir.source.rootOf(fixture.engine, fixture.session.opened[0].file)).length == 2);
/// ---
package(doir) const(ecrs.registry.EntityId)[] childrenOf(ref doir.lsp.session.Session session, ecrs.registry.EntityId entity) {
	auto block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*session.engine.store, entity);
	return block is null ? null : fp.dynarray.slice(block.related);
}

/// How many of `children`, whose parent starts at `base`, start at or before byte `at`.
///
/// Examples:
/// ---
/// doir.lsp.session.Fixture fixture;
/// assert(doir.lsp.session.open(fixture, "x : T = 1\ny : T = 2\n"));
/// scope(exit) doir.lsp.session.free(fixture);
/// auto children = childrenOf(fixture.session, doir.source.rootOf(fixture.engine, fixture.session.opened[0].file));
/// assert(childrenBefore(fixture.session, children, 0, 12) == 2);
/// ---
package(doir) size_t childrenBefore(ref doir.lsp.session.Session session, const(ecrs.registry.EntityId)[] children, size_t base, size_t at) {
	return fp.algorithms.upperBound!((offset, child) => offset < base + ecrs.context.getComponent!(doir.core.components.source.SourceSpan)(*session.engine.store, child).offset)(children, at);
}

/// The last child of `parent`, which starts at `base`, starting at or before byte `at`, or a null `Found`.
///
/// Examples:
/// ---
/// doir.lsp.session.Fixture fixture;
/// assert(doir.lsp.session.open(fixture, "x : T = 1\ny : T = 2\n"));
/// scope(exit) doir.lsp.session.free(fixture);
/// auto secondFound = childAt(fixture.session, doir.source.rootOf(fixture.engine, fixture.session.opened[0].file), 0, 12);
/// assert(secondFound.start == 10);
/// assert(secondFound.end == 19);
/// ---
package(doir) Found childAt(ref doir.lsp.session.Session session, ecrs.registry.EntityId parent, size_t base, size_t at) {
	auto children = childrenOf(session, parent);
	immutable count = childrenBefore(session, children, base, at);
	if (count == 0) return Found(ecrs.registry.invalidEntity);
	immutable span = ecrs.context.getComponent!(doir.core.components.source.SourceSpan)(*session.engine.store, children[count - 1]);
	return Found(children[count - 1], base + span.offset, base + span.offset + span.length);
}

/// Enclosing declaration chain and the start byte of the last declaration starting at or before `at`.
package(doir) struct EnclosingChain {
	fp.dynarray.DynamicArray!Found chain; /// Outermost-first enclosing declarations.
	size_t boundary; /// Start byte of the last declaration at or before `at`, or 0.
}

/// The declarations enclosing byte `at` of `file`, outermost first, each containing it, as an fp dynarray; `boundary` is where the last declaration starting at or before `at` starts, a place the whole file's tokens begin at, or 0. On refusal the chain stops short and `session.refused` is set.
///
/// Examples:
/// ---
/// static import fp.dynarray;
/// doir.lsp.session.Fixture fixture;
/// assert(doir.lsp.session.open(fixture, "n : namespace = {\n\tx : T = 1\n}\n"));
/// scope(exit) doir.lsp.session.free(fixture);
/// auto enc = enclosingAt(fixture.session, fixture.session.opened[0].file, 20);
/// scope(exit) fp.dynarray.free(enc.chain);
/// assert(fp.dynarray.size(enc.chain) == 2);
/// assert(enc.boundary == 19);
/// ---
package(doir) EnclosingChain enclosingAt(ref doir.lsp.session.Session session, ecrs.registry.EntityId file, size_t at) {
	EnclosingChain result;
	auto parent = doir.source.rootOf(*session.engine, file);
	size_t base = 0;
	for (;;) {
		immutable child = childAt(session, parent, base, at);
		if (child.entity == ecrs.registry.invalidEntity) return result;
		result.boundary = child.start;
		if (at >= child.end) return result;
		if (!fp.dynarray.pushBack(result.chain, child)) {
			session.refused = true;
			return result;
		}
		parent = child.entity;
		base = child.start;
	}
}

/// The LSP SymbolKind of declaration `entity`.
///
/// Examples:
/// ---
/// doir.lsp.session.Fixture fixture;
/// assert(doir.lsp.session.open(fixture, "n : namespace = {}\n"));
/// scope(exit) doir.lsp.session.free(fixture);
/// assert(symbolKind(fixture.session, childrenOf(fixture.session, doir.source.rootOf(fixture.engine, fixture.session.opened[0].file))[0]) == 3);
/// ---
package(doir) long symbolKind(ref doir.lsp.session.Session session, ecrs.registry.EntityId entity) {
	auto store = session.engine.store;
	const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*store, entity);
	if (flags !is null && (flags.flags & doir.core.components.ast.Flags.Namespace)) return 3; // Namespace
	immutable block = ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, entity);
	if (block && ecrs.context.hasComponent!(doir.core.components.ast.TypeDefinition)(*store, entity)) return 23; // Struct
	if (auto type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, entity))
		if (isFunctionType(*store, type.type)) return 12; // Function
	if (block) return 19; // Object
	if (ecrs.context.hasComponent!(doir.core.components.ast.ConstantVal)(*store, entity)) return 14; // Constant
	return 13; // Variable
}


// --- names -------------------------------------------------------------------

// The entry of `block`, starting at `base`, named `id`, or a null `Found`.
private Found entryNamed(ref doir.lsp.session.Session session, ecrs.registry.EntityId block, size_t base, doir.core.strings.StringId id) {
	immutable child = doir.names.entryNamed(*session.engine, block, id);
	if (child == ecrs.registry.invalidEntity) return Found(ecrs.registry.invalidEntity);
	immutable span = ecrs.context.getComponent!(doir.core.components.source.SourceSpan)(*session.engine.store, child);
	return Found(child, base + span.offset, base + span.offset + span.length);
}

/// The declaration named `name` that a read at byte `at` of `file` finds: the first segment looked up outward through the enclosing blocks, the rest through each found block's own entries.
/// A null `Found` if none is.
///
/// Examples:
/// ---
/// doir.lsp.session.Fixture fixture;
/// assert(doir.lsp.session.open(fixture, "n : namespace = {\n\tx : T = 1\n}\ny : T = n.x\n"));
/// scope(exit) doir.lsp.session.free(fixture);
/// assert(resolve(fixture.session, fixture.session.opened[0].file, 40, "n.x").start == 19);
/// ---
package(doir) Found resolve(ref doir.lsp.session.Session session, ecrs.registry.EntityId file, size_t at, const(char)[] name) {
	auto enc = enclosingAt(session, file, at);
	scope(exit) fp.dynarray.free(enc.chain);
	auto chain = enc.chain;
	size_t dot = fp.string.find(name, '.');
	if (dot == fp.pointer.notFound) dot = name.length;
	immutable first = doir.core.strings.find(*session.strings, name[0 .. dot]);
	if (first == doir.core.strings.unnamed) return Found(ecrs.registry.invalidEntity);
	Found found = Found(ecrs.registry.invalidEntity);
	for (size_t level = fp.dynarray.size(chain) + 1; level-- > 0 && found.entity == ecrs.registry.invalidEntity;)
		found = level == 0 ? entryNamed(session, doir.source.rootOf(*session.engine, file), 0, first) : entryNamed(session, chain[level - 1].entity, chain[level - 1].start, first);
	while (found.entity != ecrs.registry.invalidEntity && dot < name.length) {
		name = name[dot + 1 .. $];
		dot = fp.string.find(name, '.');
		if (dot == fp.pointer.notFound) dot = name.length;
		immutable next = doir.core.strings.find(*session.strings, name[0 .. dot]);
		found = next == doir.core.strings.unnamed ? Found(ecrs.registry.invalidEntity) : entryNamed(session, found.entity, found.start, next);
	}
	return found;
}

/// The identifier, dotted names included, that byte `at` of `text` is in, as a new fp string, and where it starts; null if there is none, or on refusal.
///
/// Identifier token found at a cursor offset and its starting byte.
package(doir) struct IdentifierMatch {
	fp.string.String name; /// Cloned identifier text, null if none was found.
	size_t start; /// Byte offset where the identifier starts.
}

/// Examples:
/// ---
/// static import fp.string;
/// doir.lsp.session.Fixture fixture;
/// assert(doir.lsp.session.open(fixture, "y : T = n.x\n"));
/// scope(exit) doir.lsp.session.free(fixture);
/// auto found = identifierAt(doir.source.textOf(fixture.engine, fixture.session.opened[0].file), 9);
/// scope(exit) fp.string.free(found.name);
/// assert(fp.string.slice(found.name) == "n.x");
/// assert(found.start == 8);
/// ---
package(doir) IdentifierMatch identifierAt(const fp.rope.Rope text, size_t at, bool* refused = null) {
	immutable lineStart = fp.rope.lineStart(text, fp.rope.lineOf(text, at));
	immutable lineEnd = fp.rope.lineEnd(text, at);
	const copied = fp.rope.text(text, lineStart, lineEnd);
	if (copied.isNull) {
		if (lineEnd > lineStart && refused !is null) *refused = true;
		return IdentifierMatch.init;
	}
	auto bytes = copied.get;
	scope(exit) fp.string.free(bytes);
	auto source = fp.string.slice(bytes);
	auto cursor = doir.core.syntax.lexer.Cursor(source);
	while (cursor.at < source.length) {
		immutable targetType = doir.core.syntax.lexer.next(cursor);
		if (targetType.kind != doir.core.syntax.lexer.TokenKind.identifier || lineStart + targetType.start > at || lineStart + targetType.start + targetType.length < at) continue;
		auto cloned = fp.string.clone(doir.core.syntax.lexer.text(targetType, source));
		if (cloned.isNull) {
			if (refused !is null) *refused = true;
			return IdentifierMatch.init;
		}
		return IdentifierMatch(cloned.get, lineStart + targetType.start);
	}
	return IdentifierMatch.init;
}

/// A declaration `declarationAt` found, and the identifier naming it: bytes `start` to `end`.
package(doir) struct Named {
	Found declaration; ///
	size_t start, end; ///
}

/// The declaration the whole identifier at byte `at` of `file` names, as `resolve` finds it, and where that identifier is; a null `declaration` if there is none there, or on refusal.
///
/// Examples:
/// ---
/// doir.lsp.session.Fixture fixture;
/// assert(doir.lsp.session.open(fixture, "x : T = 1\ny : T = x\n"));
/// scope(exit) doir.lsp.session.free(fixture);
/// immutable named = declarationAt(fixture.session, fixture.session.opened[0].file, 18);
/// assert(named.declaration.start == 0);
/// assert(named.start == 18);
/// assert(named.end == 19);
/// ---
package(doir) Named declarationAt(ref doir.lsp.session.Session session, ecrs.registry.EntityId file, size_t at) {
	auto found = identifierAt(doir.source.textOf(*session.engine, file), at, &session.refused);
	scope(exit) fp.string.free(found.name);
	if (found.name.isNull) return Named(Found(ecrs.registry.invalidEntity));
	return Named(resolve(session, file, at, fp.string.slice(found.name)), found.start, found.start + fp.string.size(found.name));
}


// --- functions ---------------------------------------------------------------

// Whether `entity` is a function type rather than a resolved call.
private bool isFunctionType(ref const ecrs.context.Context store, ecrs.registry.EntityId entity) {
	return ecrs.context.hasComponent!(doir.core.components.ast.FunctionInputs)(store, entity)
		&& !ecrs.context.hasComponent!(doir.core.components.ast.Call)(store, entity)
		&& !ecrs.context.hasComponent!(doir.core.components.ast.LookupCall)(store, entity);
}

/// The function type declaration `found` of `file` is declared with: written in place as its type, its value, or the one its type names (`WF-Par`); `ecrs.registry.invalidEntity` if none.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// doir.lsp.session.Fixture fixture;
/// assert(doir.lsp.session.open(fixture, "g : (a: T) -> T\n"));
/// scope(exit) doir.lsp.session.free(fixture);
/// assert(functionTypeOf(fixture.session, fixture.session.opened[0].file, resolve(fixture.session, fixture.session.opened[0].file, 0, "g")) != ecrs.registry.invalidEntity);
/// ---
package(doir) ecrs.registry.EntityId functionTypeOf(ref doir.lsp.session.Session session, ecrs.registry.EntityId file, Found found) {
	auto store = session.engine.store;
	foreach (step; 0 .. 2) {
		if (auto targetType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, found.entity))
			if (isFunctionType(*store, targetType.type)) return targetType.type;
		if (isFunctionType(*store, found.entity)) return found.entity;
		auto named = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(*store, found.entity);
		if (step == 1 || named is null) break;
		found = resolve(session, file, found.start, doir.core.strings.text(*session.strings, named.name));
		if (found.entity == ecrs.registry.invalidEntity) break;
	}
	return ecrs.registry.invalidEntity;
}

/// The index among `inputs`, a function type's parameters, of the one a call's argument `argument` binds: deduced parameters are never written at a call (`D-Deduce`), so it is the `argument`th of the rest.
/// `inputs.length` if there is none.
///
/// Examples:
/// ---
/// static import doir.core.components.ast;
/// static import ecrs.context;
/// static import fp.dynarray;
/// doir.lsp.session.Fixture fixture;
/// assert(doir.lsp.session.open(fixture, "g : (T: deduced type, a: T) -> T\n"));
/// scope(exit) doir.lsp.session.free(fixture);
/// immutable type = functionTypeOf(fixture.session, fixture.session.opened[0].file, resolve(fixture.session, fixture.session.opened[0].file, 0, "g"));
/// auto inputs = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(fixture.store, type).related);
/// assert(parameterOf(fixture.session, inputs, 0) == 1);
/// assert(parameterOf(fixture.session, inputs, 1) == 2);
/// ---
package(doir) size_t parameterOf(ref doir.lsp.session.Session session, const(ecrs.registry.EntityId)[] inputs, size_t argument) {
	foreach (i, parameter; inputs) {
		auto type = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(*session.engine.store, parameter);
		if (type !is null && doir.core.strings.text(*session.strings, type.name) == doir.core.components.ast.deducedTypeName) continue;
		if (argument-- == 0) return i;
	}
	return inputs.length;
}
