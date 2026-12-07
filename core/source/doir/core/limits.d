/// The implementation limits of `IL-Limit`, each the spec's minimum, which the core allows exactly.
/// A program within every one compiles on every implementation; crossing one is a diagnostic at the item that crosses it, never a crash or a hang.
///
/// Examples:
/// ---
/// static assert(maxNesting == 256);
/// static assert(maxChain == 1024);
/// ---
module doir.core.limits;

@nogc nothrow:

/// `IL-Nest`: blocks and function types written inside one another, a file's root not counted.
enum uint maxNesting = 256;

/// `IL-Chain`: answers one answer waits on in a chain, each needing the next: an alias, import, deduction or comptime call (`Q-Cycle`).
enum size_t maxChain = 1024;

/// `IL-Steps`: calls and backward branches one comptime evaluation runs (`C-Interpret`).
enum ulong maxSteps = 1UL << 24;

/// `IL-Memory`: bytes one comptime evaluation allocates and has not freed (`MEM-Comptime`).
enum ulong maxComptimeMemory = 1UL << 26;

/// `IL-Pack`: elements of a pack, which bounds a recursion unrolled over one (`F-Access`).
enum size_t maxPack = 256;

/// `IL-Deduce`: type constructors applied to one another that deduction peels (`D-Assert`).
enum size_t maxDeduce = 64;

@system unittest { // every limit is at least the minimum IL-Limit sets
	static assert(maxNesting >= 256, "IL-Nest: an implementation accepts at least 256 nested blocks and function types");
	static assert(maxChain >= 1024, "IL-Chain: an implementation follows chains of at least 1024 answers");
	static assert(maxSteps >= 1UL << 24, "IL-Steps: an implementation runs at least 2^24 steps of one comptime evaluation");
	static assert(maxComptimeMemory >= 1UL << 26, "IL-Memory: an implementation gives one comptime evaluation at least 2^26 bytes");
	static assert(maxPack >= 256, "IL-Pack: an implementation accepts packs of at least 256 elements");
	static assert(maxDeduce >= 64, "IL-Deduce: an implementation peels at least 64 nested type constructors");
}
