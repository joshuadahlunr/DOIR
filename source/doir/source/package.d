/// Source files and the input commit (`roadmap.md` Phase 2): parsing is not a memoized query but an input, as a Salsa input or a rustc `eval_always` query is.
/// `commit` reparses a file, matches its declarations against the previous parse, builds only those that are new or changed, and sets `ChangedAt` on what changed.
/// Parsed entities belong to no query's `Outputs` list, so no re-run removes them.
///
/// Matching keeps entity ids, so memos keyed by unchanged declarations stay valid.
/// A named declaration's key is its name path with its occurrence index among same-named siblings (`R-Merge` reopens a namespace that way), stored as a `PathHash`; unnamed `_` declarations are aligned by their hashes, which leave out trivia and nested declarations.
/// A declaration whose key and hash match keeps its entity and components; one whose key matches but whose hash differs keeps its entity, is rebuilt, and is marked changed; an unmatched one is new, and old ones left unmatched are removed.
/// A block that gains, loses or reorders an entry is marked changed too, so lookups through it re-run (`R-Shadow`).
/// Because matched declarations are written into their old entities, no renumbering is needed (`E-Remap`).
///
/// Each declaration gets its lexical position, an order key: a matched one keeps its key where the keys stay in order, and any other gets a key between its neighbours (`C-Order`, `M-Lexical`).
/// Spans and locations are untracked: moving text rewrites them and marks nothing changed but the file, whose text only `AT-Source` reads depend on.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.strings;
/// static import doir.query;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// immutable file = addFile(engine, strings, "a.doir");
/// assert(commit(engine, strings, file, "x : std.u8 = 5\n") == 0);
/// immutable declEntity = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, rootOf(engine, file)).related[0];
/// assert(commit(engine, strings, file, "// moved\nx : std.u8 = 5\n") == 0);
/// assert(ecrs.context.getComponent!(doir.core.components.ast.Block)(store, rootOf(engine, file)).related[0] == declEntity);
/// ---
module doir.source;

public import doir.source.commits;
public import doir.source.files;
