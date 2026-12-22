/// The components the parser writes on what it parses, besides the bindings of `doir.core.components.ast`: every parsed entity's `SourceSpan`, relative to its parent's start, with the `SourceAnnotation` that overrides it (`AT-Source`), and the syntax errors a parse recovered from, with the fixes their hints state.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable entity = ecrs.context.addEntity(store);
/// *ecrs.context.addComponent!SourceSpan(store, entity) = SourceSpan(6, 5);
/// assert(ecrs.context.getComponent!SourceSpan(store, entity).length == 5);
/// ---
module doir.core.components.source;

static import diagnose;
static import doir.core.positions;
static import doir.core.strings;
static import ecrs.registry;
static import fp.dynarray;
static import fp.string;

@nogc nothrow:


// --- locations ---------------------------------------------------------------

/// Where a parsed entity's text is, relative to its `Parent`'s start: a declaration's to its enclosing declaration's, a parameter's to its function type's.
/// A file's root block has the whole file.
struct SourceSpan {
	uint offset; /// Bytes from the parent's start.
	uint length; /// Bytes long.
}

/// A declaration's lexical position, the order key that `C-Order` reads and log entries are positioned by (`M-Lexical`).
/// A file's root block is at `doir.core.positions.root`.
struct LexicalPosition {
	doir.core.positions.Position at; /// The key.
}

/// The location a source annotation wrote on its declaration (`AT-Source`), which replaces the derived one.
struct SourceAnnotation {
	diagnose.LineColumnRange location; /// The annotated range; its file name is interned, so it outlives the text it was parsed from.
}

/// Maximum expansion-site parent chain depth followed when resolving preprocessed provenance.
enum size_t maxOriginChainDepth = 128;

/// One macro or preprocessing expansion site recorded in the shared ECRS store for diagnostic tracebacks.
struct ExpansionSite {
	ecrs.registry.EntityId fileEntity = ecrs.registry.invalidEntity; /// Source file entity containing the invocation site.
	size_t callStart = 0; /// Inclusive start byte offset of the invocation site in `fileEntity`.
	size_t callEnd = 0; /// Exclusive end byte offset of the invocation site in `fileEntity`.
	ecrs.registry.EntityId parentSite = ecrs.registry.invalidEntity; /// Enclosing expansion site entity, or `invalidEntity`.
	doir.core.strings.StringId macroName = doir.core.strings.unnamed; /// Interned macro or transform name, or `unnamed`.
}

/// One half-open byte range `[expandedStart, expandedEnd)` in a preprocessed buffer mapped back to its original file and optional expansion site.
struct OriginSpan {
	size_t expandedStart = 0; /// Inclusive start byte offset in the preprocessed output buffer.
	size_t expandedEnd = 0; /// Exclusive end byte offset in the preprocessed output buffer.
	size_t sourceStart = 0; /// Inclusive start byte offset in `fileEntity`'s verbatim text.
	size_t sourceEnd = 0; /// Exclusive end byte offset in `fileEntity`'s verbatim text.
	ecrs.registry.EntityId fileEntity = ecrs.registry.invalidEntity; /// Source file entity holding the spelling location.
	ecrs.registry.EntityId macroCallSite = ecrs.registry.invalidEntity; /// Parent expansion site entity, or `invalidEntity`.
}

/// Sorted non-overlapping provenance map attached to a preprocessed translation-unit entity.
struct OriginMap {
	fp.dynarray.DynamicArray!OriginSpan spans; /// Ordered spans sorted by ascending `expandedStart`.

	/// Releases owned span storage when the component is removed.
	///
	/// Examples:
	/// ---
	/// OriginMap map;
	/// map.finalize();
	/// assert(map.spans.isNull);
	/// ---
	void finalize() @nogc nothrow {
		fp.dynarray.free(spans);
	}
}


// --- syntax errors -----------------------------------------------------------

/// An edit a syntax error's hint states exactly: `text`, with a space before and after it where `spaceBefore` and `spaceAfter` say, written over the bytes from `from` to `to`, counted from where the error is reported, so it moves with the error.
struct SyntaxFix {
	int from; /// Where the replaced bytes start, from where the error is reported; negative before it.
	int to; /// Where the replaced bytes end, from where the error is reported; equal to `from` for an insertion.
	string text; /// What is written there, without the spaces; a view of the parser's tables, so it needs no freeing.
	bool spaceBefore; /// Whether a space goes before `text`, as in `x : T = {`.
	bool spaceAfter; /// Whether a space goes after `text`.
	string title; /// What an editor's menu calls the edit, as "Remove `;`", when `text` cannot say it; null to name `text`; a view of the parser's tables.
}

/// The most fixes one syntax error offers: one per token its hint lists.
enum maxSyntaxFixes = 10;

/// The fixes a syntax error offers, in the order its hint names them.
struct SyntaxFixes {
	SyntaxFix[maxSyntaxFixes] items; /// The first `length` are the fixes.
	size_t length; /// How many there are.
}

/// A syntax error the parse recovered from, as `SyntaxErrors` keeps it.
struct StoredError {
	uint at; /// Bytes from its holder's start to where it is reported.
	uint opening = noOpening; /// Bytes from its holder's start to the bracket a missing closer would close, or `noOpening`.
	fp.string.String message; /// What went wrong; an owned fp string.
	fp.string.String hint; /// How to fix it; an owned fp string.
	fp.string.String note; /// What DOIR expects there, for someone new to it; an owned fp string.
	SyntaxFixes fixes; /// The edits its hint states exactly, for an editor to offer.
}

/// `StoredError.opening` when no bracket is left open.
enum uint noOpening = uint.max;

/// The syntax errors found directly in a block when it was last parsed: held by the innermost block-valued declaration enclosing them, or by the file's root block, with offsets from its start, so they move with its span.
/// A commit replaces them whenever it reparses the block and leaves them alone when it skips it as unchanged.
struct SyntaxErrors {
	fp.dynarray.DynamicArray!StoredError errors; /// In source order; an owned fp dynarray.

	/// Releases the errors and their strings when the component is removed.
	///
	/// Examples:
	/// ---
	/// SyntaxErrors list;
	/// list.finalize();
	/// assert(list.errors.isNull);
	/// ---
	void finalize() @nogc nothrow {
		fp.dynarray.free(errors);
	}
}
