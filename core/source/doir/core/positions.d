/// Lexical positions as order keys (`C-Order`, `M-Lexical`, `L-Freeze`): every declaration of a file gets a `Position`, and positions totally order a file's declarations in preorder, a block's contents after the block and before its next sibling.
///
/// A position is not an ordinal.
/// A new one can always be made between two neighbours, so inserting a declaration gives it a key between theirs and leaves every other key, and every log entry positioned by one, as it was (`roadmap.md` Phase 1).
///
/// A key is a sequence of digit segments, one per nesting level, each segment ending in a 0 digit; the other digits are at least 1, and a segment never ends in digit 1, so there is always room below it.
/// Keys are interned, so equal keys have equal `Position`s and a position compares and hashes as a number inside a query key.
///
/// Examples:
/// ---
/// Positions positions;
/// scope(exit) free(positions);
/// immutable firstPos = between(positions, root, end, end);
/// immutable thirdPos = between(positions, root, firstPos, end);
/// immutable secondPos = between(positions, root, firstPos, thirdPos);
/// immutable inA = between(positions, firstPos, end, end);
/// assert(precedes(positions, firstPos, inA));
/// assert(precedes(positions, inA, secondPos));
/// assert(precedes(positions, secondPos, thirdPos));
/// ---
module doir.core.positions;

static import bc.interner;
static import fp.lifecycle;
static import fp.pointer;

version(unittest) static import fp.testing;

@nogc nothrow:


// --- types and layout --------------------------------------------------------

/// An interned order key.
/// Compare two with `compare` or `precedes`, never by `value`.
struct Position {
	uint value = uint.max; /// The key's index in its `Positions` table.
}

/// The empty key: the position of a file's root block, before every declaration in it and the parent of its top-level declarations.
enum Position root = Position(0);

/// The greatest position, after every declaration: an open bound to `between`, and where an unpositioned effect applies.
/// A read at `end` sees every effect.
enum Position end = Position.init;

/// What `between` gives when an allocation is refused; no key has it.
enum Position refused = Position(uint.max - 1);

// Digits are 1 .. maxDigit; maxDigit + 1 still fits, so a midpoint never overflows.
private enum ulong maxDigit = ulong.max - 1;

/// The interning table of order keys.
/// Any thread may make positions at once (`bc.interner`); `free` it from one thread.
/// It holds no entity ids, so `E-Remap` leaves it alone.
struct Positions {
	bc.interner.Interner!ulong keys; /// Underlying order-key interner (the key of `Position(i + 1)` is id `i`; `root` has no storage).
}

/// Checks `positions`'s internal interner invariants.
///
/// Params:
///   positions = position table to validate
/// Returns: true if the underlying interner invariants hold.
///
/// Examples:
/// ---
/// Positions positions;
/// assert(validateInvariants(positions));
/// ---
bool validateInvariants(ref const Positions positions) {
	return bc.interner.validateInvariants(positions.keys);
}


// --- queries -----------------------------------------------------------------

private const(ulong)[] digitsOf(ref const Positions positions, Position position) @trusted {
	if (position == root) return null;
	assert(position != end, "p != end");

	return bc.interner.items(positions.keys, position.value - 1);
}

/// Returns the interned digit sequence of `position` (empty for `root`), for serialization across stores.
/// `position` must not be `end` or `refused`.
///
/// Params:
///   positions = The lexical position table.
///   position = A valid non-sentinel position.
///
/// Returns: The order key's digit slice.
///
/// Examples:
/// ---
/// Positions positions;
/// scope(exit) free(positions);
/// assert(digits(positions, root).length == 0);
/// immutable firstPos = between(positions, root, end, end);
/// assert(digits(positions, firstPos).length > 0);
/// ---
const(ulong)[] digits(ref const Positions positions, Position position) {
	assert(position != refused, "refused position has no digits");
	return digitsOf(positions, position);
}

/// Interns a raw digit sequence back into `positions`, returning `root` for an empty sequence or `refused` on allocation refusal.
///
/// Params:
///   positions = Target lexical position table.
///   keyDigits = Digit sequence previously obtained from `digits`.
///
/// Returns: Interned `Position`, or `refused` on allocation failure.
///
/// Examples:
/// ---
/// Positions source, target;
/// scope(exit) free(source);
/// scope(exit) free(target);
/// immutable first = between(source, root, end, end);
/// immutable second = between(source, root, first, end);
/// immutable mappedFirst = internDigits(target, digits(source, first));
/// immutable mappedSecond = internDigits(target, digits(source, second));
/// assert(precedes(target, mappedFirst, mappedSecond));
/// ---
Position internDigits(ref Positions positions, const(ulong)[] keyDigits) {
	if (keyDigits.length == 0) return root;
	return intern(positions, keyDigits);
}

/// Orders `a` and `b`: negative if `a` comes first, zero if they are the same position, positive otherwise.
/// `end` comes after every other position.
///
/// Params:
///   positions = The lexical position table.
///   firstPos = The first lexical position.
///   secondPos = The second lexical position.
///
/// Returns: The computed numeric result.
/// Examples:
/// ---
/// Positions positions;
/// scope(exit) free(positions);
/// immutable firstPos = between(positions, root, end, end);
/// assert(compare(positions, root, firstPos) < 0);
/// assert(compare(positions, firstPos, end) < 0);
/// assert(compare(positions, firstPos, firstPos) == 0);
/// ---
int compare(ref const Positions positions, Position firstPos, Position secondPos) {
	if (firstPos == secondPos) return 0;
	if (firstPos == end) return 1;
	if (secondPos == end) return -1;
	auto midPos = digitsOf(positions, firstPos), y = digitsOf(positions, secondPos);
	foreach (i; 0 .. midPos.length < y.length ? midPos.length : y.length)
		if (midPos[i] != y[i]) return midPos[i] < y[i] ? -1 : 1;
	return midPos.length < y.length ? -1 : 1;
}

/// Whether `a` comes strictly before `b`: whether an effect at `a` is visible to a read at `b` (`C-Order`, `L-Freeze`).
///
/// Params:
///   positions = The lexical position table.
///   firstPos = The first lexical position.
///   secondPos = The second lexical position.
///
/// Returns: True on success, or false on failure or allocation refusal.
/// Examples:
/// ---
/// Positions positions;
/// scope(exit) free(positions);
/// immutable firstPos = between(positions, root, end, end);
/// assert(precedes(positions, firstPos, end));
/// assert(!precedes(positions, firstPos, firstPos));
/// ---
bool precedes(ref const Positions positions, Position firstPos, Position secondPos) {
	return compare(positions, firstPos, secondPos) < 0;
}


// --- creation and freeing ----------------------------------------------------

private Position intern(ref Positions positions, const(ulong)[] digits) {
	immutable id = bc.interner.intern(positions.keys, digits);
	if (id == bc.interner.refused) return refused;
	assert(id + 1 < refused.value, "more keys than a Position can name");
	return Position(id + 1);
}

// The segment of `child`'s key below `parent`, without its terminating 0.
private const(ulong)[] localOf(ref const Positions positions, Position parent, Position child) {
	auto position = digitsOf(positions, parent), thirdPos = digitsOf(positions, child);
	assert(thirdPos.length > position.length, "sibling is not a child of parent");
	assert(thirdPos[0 .. position.length] == position, "sibling is not a child of parent");
	assert(thirdPos[$ - 1] == 0, "sibling is not a child of parent");

	return thirdPos[position.length .. $ - 1];
}

/// A new position for a child of `parent`, after sibling `previous` and before sibling `next`; pass `end` for either to leave that side open.
/// `previous` must come before `next`, and both must be children of `parent`.
/// The same arguments give the same position.
///
/// Returns `refused` if allocation fails, leaving `positions` as it was.
///
/// Params:
///   positions = The lexical position table.
///   parent = The `parent` argument.
///   previous = The `previous` argument.
///   next = The `next` argument.
///
/// Returns: The computed result.
/// Examples:
/// ---
/// Positions positions;
/// scope(exit) free(positions);
/// immutable first = between(positions, root, end, end);
/// immutable before = between(positions, root, end, first);
/// assert(precedes(positions, before, first));
/// assert(between(positions, root, end, first) == before);
/// ---
Position between(ref Positions positions, Position parent, Position previous, Position next) @trusted {
	auto low = previous == end ? null : localOf(positions, parent, previous);
	auto high = next == end ? null : localOf(positions, parent, next);
	assert(previous == end || next == end || precedes(positions, previous, next), "previous == end || next == end || precedes(positions, previou...");


	auto prefix = digitsOf(positions, parent);
	// The loop ends at most two digits past the longer sibling's, and a 0 terminates the key.
	immutable capacity = prefix.length + (low.length > high.length ? low.length : high.length) + 3;
	mixin fp.pointer.allocateOnStack!(ulong, "digits", "capacity");
	fp.lifecycle.copy(digits[0 .. prefix.length], prefix);
	size_t count = prefix.length;
	bool bounded = next != end;
	for (size_t i = 0;; ++i) {
		// Past the end of `low`, a virtual 0 sits below every digit.
		immutable ulong firstPos = i < low.length ? low[i] : 0;
		assert(!bounded || i < high.length, "!bounded || i < high.length");

		immutable ulong secondPos = bounded ? high[i] : maxDigit + 1;
		ulong middle = firstPos + (secondPos - firstPos) / 2;
		if (middle < 2) middle = 2; // a key never ends in digit 1
		ulong digit;
		bool done = false;
		if (firstPos == secondPos) digit = firstPos;
		else if (middle > firstPos && middle < secondPos) {
			digit = middle;
			done = true;
		} else if (firstPos == 0) {
			// `low` has ended and `b` is 1 or 2: take 1, which leaves `high` behind only if `b` is 2.
			digit = 1;
			if (secondPos > 1) bounded = false;
		} else {
			digit = firstPos;
			bounded = false;
		}
		assert(count < capacity - 1, "count < capacity - 1");

		digits[count++] = digit;
		if (done) break;
	}
	digits[count++] = 0;
	return intern(positions, digits[0 .. count]);
}

/// Releases every key and the table, leaving `positions` empty and reusable.
///
/// Params:
///   positions = The lexical position table.
/// Examples:
/// ---
/// Positions positions;
/// cast(void) between(positions, root, end, end);
/// free(positions);
/// ---
void free(ref Positions positions) {
	bc.interner.free(positions.keys);
}



@system unittest {
	Positions positions;
	scope(exit) free(positions);

	// Repeated insertion at the front, at the back and in one gap keeps a strict order.
	enum nodeCount = 200;
	Position[nodeCount * 3] order;
	size_t count = 0;
	Position first = between(positions, root, end, end), last = first;
	order[count++] = first;
	foreach (i; 0 .. nodeCount) {
		first = between(positions, root, end, first);
		last = between(positions, root, last, end);
		order[count++] = first;
		order[count++] = last;
	}
	Position low = first, high = between(positions, root, first, end);
	foreach (i; 0 .. nodeCount) {
		immutable middle = between(positions, root, low, high);
		assert(precedes(positions, low, middle), "precedes(positions, low, middle)");
		assert(precedes(positions, middle, high), "precedes(positions, middle, high)");

		if (i % 2) low = middle; else high = middle;
	}
	foreach (i; 0 .. count)
		foreach (j; 0 .. count)
			assert((compare(positions, order[i], order[j]) == 0) == (order[i] == order[j]), "(compare(positions, order[i], order[j]) == 0) == (order[i] ==...");


	// Children sort after their parent and before its next sibling, at any depth.
	immutable left = between(positions, root, end, end);
	immutable right = between(positions, root, left, end);
	immutable middle = between(positions, root, left, right);
	immutable inLeft = between(positions, left, end, end);
	immutable deep = between(positions, inLeft, end, end);
	immutable inMiddle = between(positions, middle, end, end);
	assert(precedes(positions, left, inLeft), "left precedes its child");
	assert(precedes(positions, inLeft, deep), "inLeft precedes deep");
	assert(precedes(positions, deep, middle), "deep precedes middle");
	assert(precedes(positions, middle, inMiddle), "middle precedes its child");
	assert(precedes(positions, inMiddle, right), "inMiddle precedes right");
	assert(precedes(positions, root, left), "root precedes left");
	assert(precedes(positions, right, end), "right precedes end");

	// A refused allocation at any step leaves the positions as they were; budgets cover every step at every table size.
	Positions rationed;
	scope(exit) free(rationed);
	Position previous = end;
	foreach (i; 0 .. 100) {
		for (size_t budget = 0;; ++budget) {
			auto allocator = fp.testing.limitAllocations(budget);
			immutable next = between(rationed, root, previous, end);
			fp.testing.restoreAllocator(allocator);
			if (next != refused) {
				assert(next.value == i + 1, "next.value == i + 1");
				assert((previous == end || precedes(rationed, previous, next)), "(previous == end || precedes(rationed, previous, next))");

				previous = next;
				break;
			}
			assert(bc.interner.count(rationed.keys) == i, "bc.interner.count(rationed.keys) == i");

		}
	}
}
