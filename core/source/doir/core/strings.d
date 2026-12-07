/// Interned strings: each distinct text gets one `StringId`, so a `Name` or `SymbolName` compares and hashes as a number (`doir.spec.md` Part II §1).
///
/// Examples:
/// ---
/// Strings strings;
/// scope(exit) free(strings);
/// immutable first = intern(strings, "add");
/// assert(first != refused);
/// assert(intern(strings, "add") == first);
/// assert(text(strings, first) == "add");
/// ---
module doir.core.strings;

static import bc.interner;

version(unittest) static import fp.testing;

@nogc nothrow:


// --- types and layout --------------------------------------------------------

/// The id of an interned string, dense from 0 in interning order.
/// A struct rather than an integer, so an overload taking a name never accepts an `EntityId`.
struct StringId {
	uint value = uint.max; /// The index of the string's text.
}

/// The id no string has, and a `StringId`'s initial value: what `find` gives for a text never interned, and what the parser passes for the name of a `_` declaration, which gets no `Name` component.
enum StringId unnamed = StringId(bc.interner.notInterned);

/// What `intern` gives when an allocation is refused; no string has it either.
enum StringId refused = StringId(bc.interner.refused);

/// The interning table: one copy of each text, NUL-terminated, indexed by id.
/// Any thread may intern or look up at once (`bc.interner`); `free` it from one thread once no other uses it.
struct Strings {
	bc.interner.Interner!char table; /// Underlying concurrent string interner.
}

/// Checks `strings`'s internal interner invariants.
///
/// Params:
///   strings = string table to validate
/// Returns: true if the underlying interner invariants hold.
///
/// Examples:
/// ---
/// Strings strings;
/// assert(validateInvariants(strings));
/// ---
bool validateInvariants(ref const Strings strings) {
	return bc.interner.validateInvariants(strings.table);
}


// --- queries -----------------------------------------------------------------

/// The text of `id`, which must be a valid id.
/// The slice stays valid until `free`, and is followed by a NUL.
///
/// Params:
///   strings = The interned string table.
///   id = The `id` argument.
///
/// Returns: The resulting text.
/// Examples:
/// ---
/// Strings strings;
/// scope(exit) free(strings);
/// assert(text(strings, intern(strings, "std.add")) == "std.add");
/// ---
const(char)[] text(ref const Strings strings, StringId id) {
	return bc.interner.items(strings.table, id.value);
}

// wrapper: gives the interner's id its own type, so a name never passes for an `EntityId`
/// The id of `value`, or `unnamed` if it was never interned.
///
/// Params:
///   strings = String table to search.
///   value = Text to look up.
///
/// Returns: The interned `StringId`, or `unnamed` if absent.
///
/// Examples:
/// ---
/// Strings strings;
/// scope(exit) free(strings);
/// assert(find(strings, "x") == unnamed);
/// immutable found = intern(strings, "x");
/// assert(find(strings, "x") == found);
/// ---
StringId find(ref Strings strings, const(char)[] value) {
	return StringId(bc.interner.find(strings.table, value));
}


// --- creation and freeing ----------------------------------------------------

// wrapper: gives the interner's id its own type, so a name never passes for an `EntityId`
/// The id of `value`, interning a copy of it if it is new.
/// Any thread may call it at once with any other.
///
/// Params:
///   strings = String table to intern into.
///   value = Text to intern.
///
/// Returns: `refused` if allocation fails, leaving the strings as they were.
///
/// Examples:
/// ---
/// Strings strings;
/// scope(exit) free(strings);
/// immutable first = intern(strings, "a");
/// assert(intern(strings, "a") == first);
/// assert(intern(strings, "b") != first);
/// ---
StringId intern(ref Strings strings, const(char)[] value) {
	immutable id = StringId(bc.interner.intern(strings.table, value));
	assert(id == refused || text(strings, id) == value, "an id that does not spell what was interned");
	return id;
}

/// The number of strings interned.
///
/// Params:
///   strings = The interned string table.
///
/// Returns: The computed numeric result.
/// Examples:
/// ---
/// Strings strings;
/// scope(exit) free(strings);
/// cast(void) intern(strings, "a");
/// assert(count(strings) == 1);
/// ---
size_t count(ref const Strings strings) {
	return bc.interner.count(strings.table);
}

/// Releases every string, leaving `strings` empty and reusable.
///
/// Params:
///   strings = The interned string table.
/// Examples:
/// ---
/// Strings strings;
/// cast(void) intern(strings, "a");
/// free(strings);
/// ---
void free(ref Strings strings) {
	bc.interner.free(strings.table);
}


version(unittest) static import fp.string;

@system unittest {
	Strings strings;
	scope(exit) free(strings);
	assert(find(strings, "") == unnamed, "find(strings, \"\") == unnamed");

	immutable empty = intern(strings, "");
	assert(empty != refused, "empty != refused");
	assert(text(strings, empty) == "", "text(strings, empty) == \"\"");

	foreach (i; 0 .. 100) {
		auto name = fp.string.joined("n", i).get;
		scope(exit) fp.string.free(name);
		immutable id = intern(strings, fp.string.slice(name));
		assert(id.value == i + 1, "id.value == i + 1");
		assert(text(strings, id) == fp.string.slice(name), "text(strings, id) == fp.string.slice(name)");

	}
	assert(intern(strings, "n42").value == 43, "intern(strings, \"n42\").value == 43");

	assert(count(strings) == 101, "count(strings) == 101");


	// A refused allocation at any step leaves the strings as they were; budgets cover every step at every table size.
	Strings rationed;
	scope(exit) free(rationed);
	foreach (i; 0 .. 100) {
		auto name = fp.string.joined("n", i).get;
		scope(exit) fp.string.free(name);
		const spelled = fp.string.slice(name);
		for (size_t budget = 0;; ++budget) {
			auto previous = fp.testing.limitAllocations(budget);
			immutable id = intern(rationed, spelled);
			fp.testing.restoreAllocator(previous);
			if (id != refused) {
				assert(id.value == i, "id.value == i");
				assert(text(rationed, id) == spelled, "text(rationed, id) == spelled");

				break;
			}
			assert(count(rationed) == i, "count(rationed) == i");
			assert(find(rationed, spelled) == unnamed, "find(rationed, spelled) == unnamed");

		}
	}
}
