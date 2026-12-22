/// What the language server's features ask of the store (`roadmap.md` Phase 3): the declarations at a position, found through each block's `SourceSpan`s, and what a name read there resolves to.
module doir.lsp.store;

static import doir.build;
static import doir.components.source;
static import doir.core.components.ast;
static import doir.core.components.source;
static import doir.core.imports;
static import doir.core.modules;
static import doir.core.strings;
static import doir.core.syntax.lexer;
static import doir.lsp.semantics;
static import doir.lsp.session;
static import doir.names;
static import doir.source;
static import ecrs.context;
static import ecrs.registry;
static import fp.algorithms;
static import fp.dynarray;
static import fp.io;
static import fp.pointer;
static import fp.rope;
static import fp.string;

@nogc nothrow:


// --- the tree ----------------------------------------------------------------

/// A declaration found in the tree, with its absolute span and owning `SourceFile`; `entity` is `ecrs.registry.invalidEntity` when none was.
package(doir) struct Found {
	ecrs.registry.EntityId entity; ///
	size_t start, end; ///
	ecrs.registry.EntityId file = ecrs.registry.invalidEntity; /// Owning `SourceFile` entity in `Session.engine`, or `invalidEntity` when `binaryOnly` is true.
	bool binaryOnly = false; /// True when `entity` was loaded from a source-less `.bin.doir` Tier 1 interface.
}

/// The children of block `entity`, or none if it is not a block.
///
/// Examples:
/// ---
/// static import doir.source;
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
/// static import doir.source;
/// doir.lsp.session.Fixture fixture;
/// assert(doir.lsp.session.open(fixture, "x : T = 1\ny : T = 2\n"));
/// scope(exit) doir.lsp.session.free(fixture);
/// auto children = childrenOf(fixture.session, doir.source.rootOf(fixture.engine, fixture.session.opened[0].file));
/// assert(childrenBefore(fixture.session, children, 0, 12) == 2);
/// ---
package(doir) size_t childrenBefore(ref doir.lsp.session.Session session, const(ecrs.registry.EntityId)[] children, size_t base, size_t at) {
	return fp.algorithms.upperBound!((offset, child) {
		const span = ecrs.context.findComponent!(doir.core.components.source.SourceSpan)(*session.engine.store, child);
		return offset < base + (span is null ? 0 : span.offset);
	})(children, at);
}

/// The last child of `parent`, which starts at `base`, starting at or before byte `at`, or a null `Found`.
///
/// Examples:
/// ---
/// static import doir.source;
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
	const spanPtr = ecrs.context.findComponent!(doir.core.components.source.SourceSpan)(*session.engine.store, children[count - 1]);
	immutable span = spanPtr is null ? doir.core.components.source.SourceSpan(0, 0) : *spanPtr;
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
/// static import doir.source;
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

// The entry of `block`, starting at `base` in `file`, named `id`, or a null `Found`.
private Found entryNamed(ref doir.lsp.session.Session session, ecrs.registry.EntityId file, ecrs.registry.EntityId block, size_t base, doir.core.strings.StringId id) {
	immutable child = doir.names.entryNamed(*session.engine, block, id);
	if (child == ecrs.registry.invalidEntity) return Found(ecrs.registry.invalidEntity);
	const spanPtr = ecrs.context.findComponent!(doir.core.components.source.SourceSpan)(*session.engine.store, child);
	immutable span = spanPtr is null ? doir.core.components.source.SourceSpan(0, 0) : *spanPtr;
	return Found(child, base + span.offset, base + span.offset + span.length, file, false);
}

private enum size_t maxImportDepth = 16;

// Whether `entry` is visible to importers (`I-Export`, `I-ExportNS`): exported directly (and not `internal`), or a namespace containing an exported entry.
// bounded: `maxImportDepth`
private bool isExportedForLsp(ref const ecrs.context.Context store, ecrs.registry.EntityId entry, size_t depth = 0) {
	if (depth >= maxImportDepth) return false;
	const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(store, entry);
	if (flags !is null && (flags.flags & doir.core.components.ast.Flags.Internal)) return false;
	if (flags !is null && (flags.flags & doir.core.components.ast.Flags.Export)) return true;
	if (flags is null || (flags.flags & doir.core.components.ast.Flags.Namespace) == 0) return false;
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(store, entry);
	if (block is null) return false;
	foreach (child; fp.dynarray.slice(block.related))
		if (isExportedForLsp(store, child, depth + 1)) return true;
	return false;
}

// Finds string literal bytes bound to `nameId` in `block` or any enclosing block of `file`.
private const(char)[] findImportPathLiteral(ref doir.lsp.session.Session session, ecrs.registry.EntityId block, doir.core.strings.StringId nameId) {
	auto store = session.engine.store;
	ecrs.registry.EntityId cursor = block;
	foreach (climb; 0 .. maxImportDepth * 2) {
		if (cursor == ecrs.registry.invalidEntity) break;
		immutable declaration = doir.names.entryNamed(*session.engine, cursor, nameId);
		if (declaration != ecrs.registry.invalidEntity) {
			if (const constant = ecrs.context.findComponent!(doir.core.components.ast.ConstantVal)(*store, declaration))
				if (constant.kind == doir.core.components.ast.ConstantVal.Kind.bytes)
					return doir.core.strings.text(*session.strings, constant.bytesValue);
		}
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, cursor);
		if (parent is null) break;
		cursor = parent.parent;
	}
	return null;
}

// Returns an open or background-loaded `SourceFile` entity for canonical `.doir` path `canonical` (preferring live open buffers).
private ecrs.registry.EntityId ensureSourceFileForPath(ref doir.lsp.session.Session session, const(char)[] canonical) {
	if (auto opened = doir.lsp.session.findOpenByPath(session, canonical))
		return opened.file;
	const readOpt = fp.io.readFile(canonical);
	if (readOpt.isNull) return ecrs.registry.invalidEntity;
	auto textOwned = cast(fp.string.String) readOpt.get;
	scope(exit) fp.string.free(textOwned);
	const textSlice = fp.string.slice(textOwned);
	immutable textHash = doir.core.modules.hashText(textSlice);

	foreach (ref item; fp.dynarray.slice(session.imported)) {
		if (fp.string.slice(item.path) != canonical) continue;
		if (item.textHash != textHash) {
			if (doir.source.commit(*session.engine, *session.strings, item.file, textSlice) == fp.pointer.allocationRefused) {
				session.refused = true;
				return ecrs.registry.invalidEntity;
			}
			item.textHash = textHash;
		}
		return item.file;
	}

	immutable file = doir.source.addFile(*session.engine, *session.strings, canonical);
	if (file == ecrs.registry.invalidEntity || doir.source.commit(*session.engine, *session.strings, file, textSlice) == fp.pointer.allocationRefused) {
		session.refused = true;
		return ecrs.registry.invalidEntity;
	}
	const pathCopy = fp.string.clone(canonical);
	const uriCopy = fp.string.startsWith(canonical, "/") ? fp.string.joined("file://", canonical) : fp.string.joined("file:///", canonical);
	if (pathCopy.isNull || uriCopy.isNull) {
		if (!pathCopy.isNull) fp.string.free(cast(fp.string.String) pathCopy.get);
		if (!uriCopy.isNull) fp.string.free(cast(fp.string.String) uriCopy.get);
		session.refused = true;
		return ecrs.registry.invalidEntity;
	}
	auto pathOwned = cast(fp.string.String) pathCopy.get;
	auto uriOwned = cast(fp.string.String) uriCopy.get;
	if (!fp.dynarray.pushBack(session.imported, doir.lsp.session.ImportedFile(pathOwned, uriOwned, file, textHash))) {
		fp.string.free(pathOwned);
		fp.string.free(uriOwned);
		session.refused = true;
		return ecrs.registry.invalidEntity;
	}
	return file;
}

// Loads Tier 1 of a `.bin.doir` file into `session.workspace` (cached in `session.binaries`), returning its root entity or `invalidEntity`.
private ecrs.registry.EntityId ensureBinaryModule(ref doir.lsp.session.Session session, const(char)[] canonical) @trusted {
	if (session.workspace is null || session.prelude is null) return ecrs.registry.invalidEntity;
	const readOpt = fp.io.readFile(canonical);
	if (readOpt.isNull) return ecrs.registry.invalidEntity;
	auto rawOwned = cast(fp.string.String) readOpt.get;
	scope(exit) fp.string.free(rawOwned);
	const rawBytes = cast(const(ubyte)[]) fp.string.slice(rawOwned);
	immutable rawHash = doir.core.modules.hashBytes(rawBytes);

	foreach (ref item; fp.dynarray.slice(session.binaries))
		if (fp.string.slice(item.path) == canonical && item.rawHash == rawHash)
			return item.root;

	if (!doir.lsp.semantics.ensureSharedBase(*session.workspace, *session.engine, *session.strings, doir.build.Prelude(session.prelude, session.moduleRoot, null, session.builtinOverlay))) {
		session.refused = true;
		return ecrs.registry.invalidEntity;
	}
	if (session.workspace.base.unreadable || session.workspace.base.tower.failed) return ecrs.registry.invalidEntity;
	auto evaluation = &session.workspace.base.semantics.evaluation;
	immutable loadedRoot = doir.core.modules.loadModuleInterface(*evaluation, ecrs.registry.invalidEntity, rawBytes, canonical, 0, doir.core.modules.TargetCheck.ignore);
	if (loadedRoot == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;

	const pathCopy = fp.string.clone(canonical);
	if (pathCopy.isNull) {
		session.refused = true;
		return loadedRoot;
	}
	auto pathOwned = cast(fp.string.String) pathCopy.get;
	if (!fp.dynarray.pushBack(session.binaries, doir.lsp.session.LoadedBinary(pathOwned, loadedRoot, rawHash))) {
		fp.string.free(pathOwned);
		session.refused = true;
	}
	return loadedRoot;
}

// Finds direct child named `name` inside a binary `.bin.doir` block entity (unwrapping `Alias` proxies).
private Found entryInBinaryBlock(ref doir.lsp.session.Session session, ecrs.registry.EntityId block, const(char)[] name) {
	auto store = session.engine.store;
	ecrs.registry.EntityId targetBlock = block;
	if (const alias_ = ecrs.context.findComponent!(doir.core.components.ast.Alias)(*store, targetBlock))
		if (alias_.target != ecrs.registry.invalidEntity) targetBlock = alias_.target;
	const entries = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, targetBlock);
	if (entries is null) return Found(ecrs.registry.invalidEntity);
	foreach (child; fp.dynarray.slice(entries.related)) {
		const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, child);
		if (named is null || doir.core.strings.text(*session.strings, named.value) != name) continue;
		return Found(child, 0, 0, ecrs.registry.invalidEntity, true);
	}
	return Found(ecrs.registry.invalidEntity);
}

// Searches `std.import(...)` calls inside `block` of `file` for an exported member named `segmentName`.
// bounded: `maxImportDepth`
private Found resolveViaImports(ref doir.lsp.session.Session session, ecrs.registry.EntityId file, ecrs.registry.EntityId block, const(char)[] segmentName, size_t depth) {
	if (depth >= maxImportDepth || file == ecrs.registry.invalidEntity) return Found(ecrs.registry.invalidEntity);
	auto store = session.engine.store;
	const source = ecrs.context.findComponent!(doir.components.source.SourceFile)(*store, file);
	const baseFile = source is null ? "" : doir.core.strings.text(*session.strings, source.path);
	foreach (child; childrenOf(session, block)) {
		const call = ecrs.context.findComponent!(doir.core.components.ast.LookupCall)(*store, child);
		if (call is null || doir.core.strings.text(*session.strings, call.name) != "std.import") continue;
		const inputs = ecrs.context.findComponent!(doir.core.components.ast.LookupFunctionInputs)(*store, child);
		if (inputs is null || fp.dynarray.size(inputs.names) != 1) continue;
		const rawPath = findImportPathLiteral(session, block, inputs.names[0]);
		if (rawPath.length == 0) continue;
		const normOpt = doir.core.imports.normalizePath(baseFile, rawPath);
		if (normOpt.isNull) continue;
		auto normOwned = cast(fp.string.String) normOpt.get;
		scope(exit) fp.string.free(normOwned);
		const canonical = fp.string.slice(normOwned);
		if (doir.core.modules.isBinaryModulePath(canonical)) {
			immutable binRoot = ensureBinaryModule(session, canonical);
			if (binRoot == ecrs.registry.invalidEntity) continue;
			immutable hit = entryInBinaryBlock(session, binRoot, segmentName);
			if (hit.entity != ecrs.registry.invalidEntity) return hit;
			continue;
		}
		immutable targetFile = ensureSourceFileForPath(session, canonical);
		if (targetFile == ecrs.registry.invalidEntity) continue;
		immutable targetRoot = doir.source.rootOf(*session.engine, targetFile);
		immutable wantedId = doir.core.strings.find(*session.strings, segmentName);
		if (wantedId != doir.core.strings.unnamed) {
			immutable hit = entryNamed(session, targetFile, targetRoot, 0, wantedId);
			if (hit.entity != ecrs.registry.invalidEntity && isExportedForLsp(*store, hit.entity))
				return hit;
		}
		// Check exported namespaces inside `targetRoot` that themselves re-export via `std.import`.
		immutable nested = resolveViaExportedReexports(session, targetFile, targetRoot, segmentName, depth + 1);
		if (nested.entity != ecrs.registry.invalidEntity) return nested;
	}
	return Found(ecrs.registry.invalidEntity);
}

// bounded: `maxImportDepth`
private Found resolveViaExportedReexports(ref doir.lsp.session.Session session, ecrs.registry.EntityId targetFile, ecrs.registry.EntityId targetRoot, const(char)[] segmentName, size_t depth) {
	if (depth >= maxImportDepth) return Found(ecrs.registry.invalidEntity);
	const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*session.engine.store, targetRoot);
	if (flags is null || (flags.flags & doir.core.components.ast.Flags.Export) == 0)
		return Found(ecrs.registry.invalidEntity);
	return resolveViaImports(session, targetFile, targetRoot, segmentName, depth + 1);
}

/// The declaration named `name` that a read at byte `at` of `file` finds: the first segment looked up outward through the enclosing blocks (including `std.import` targets with open-document shadowing), the rest through each found block's own entries and imports.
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
	const firstSegment = name[0 .. dot];
	immutable first = doir.core.strings.find(*session.strings, firstSegment);
	Found found = Found(ecrs.registry.invalidEntity);
	immutable root = doir.source.rootOf(*session.engine, file);
	for (size_t level = fp.dynarray.size(chain) + 1; level-- > 0 && found.entity == ecrs.registry.invalidEntity;) {
		immutable scopeBlock = level == 0 ? root : chain[level - 1].entity;
		immutable scopeStart = level == 0 ? 0 : chain[level - 1].start;
		if (first != doir.core.strings.unnamed)
			found = entryNamed(session, file, scopeBlock, scopeStart, first);
		if (found.entity == ecrs.registry.invalidEntity)
			found = resolveViaImports(session, file, scopeBlock, firstSegment, 0);
	}
	while (found.entity != ecrs.registry.invalidEntity && dot < name.length) {
		name = name[dot + 1 .. $];
		dot = fp.string.find(name, '.');
		if (dot == fp.pointer.notFound) dot = name.length;
		const nextSegment = name[0 .. dot];
		if (found.binaryOnly) {
			found = entryInBinaryBlock(session, found.entity, nextSegment);
			continue;
		}
		immutable currentFile = found.file == ecrs.registry.invalidEntity ? file : found.file;
		immutable next = doir.core.strings.find(*session.strings, nextSegment);
		Found child = next == doir.core.strings.unnamed ? Found(ecrs.registry.invalidEntity) : entryNamed(session, currentFile, found.entity, found.start, next);
		if (child.entity == ecrs.registry.invalidEntity)
			child = resolveViaImports(session, currentFile, found.entity, nextSegment, 1);
		found = child;
	}
	return found;
}

/// Extends `first` (`TokenKind.identifier`) across contiguous `.` + `identifier` segments, advancing `cursor` past the full `Path`.
package(doir) size_t extendPath(ref doir.core.syntax.lexer.Cursor cursor, doir.core.syntax.lexer.Token first) {
	size_t end = first.start + first.length;
	while (cursor.at == end && cursor.at < cursor.source.length) {
		auto probe = cursor;
		immutable dotTok = doir.core.syntax.lexer.next(probe);
		if (dotTok.kind != doir.core.syntax.lexer.TokenKind.dot || dotTok.start != end || probe.at >= probe.source.length) break;
		immutable segTok = doir.core.syntax.lexer.next(probe);
		if (segTok.kind != doir.core.syntax.lexer.TokenKind.identifier || segTok.start != end + 1) break;
		end = segTok.start + segTok.length;
		cursor = probe;
	}
	return end;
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
/// static import doir.source;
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
		immutable first = doir.core.syntax.lexer.next(cursor);
		if (first.kind != doir.core.syntax.lexer.TokenKind.identifier) continue;
		immutable pathEnd = extendPath(cursor, first);
		if (lineStart + first.start > at || lineStart + pathEnd < at) continue;
		auto cloned = fp.string.clone(source[first.start .. pathEnd]);
		if (cloned.isNull) {
			if (refused !is null) *refused = true;
			return IdentifierMatch.init;
		}
		return IdentifierMatch(cloned.get, lineStart + first.start);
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
		if (step == 1 || named is null || found.binaryOnly) break;
		immutable lookupFile = found.file == ecrs.registry.invalidEntity ? file : found.file;
		found = resolve(session, lookupFile, found.start, doir.core.strings.text(*session.strings, named.name));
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
