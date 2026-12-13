/// Writes `architecture.mizu.instructions.doir`, Mizu's instruction ids as DOIR constants, from `mizu.lookup.defaultLookup` (`roadmap.md` Phase 7c).
/// The Mizu backend encodes each opcode with these ids, and a Mizu binary's header carries the table hash, so they must come from the Mizu that runs the binary.
/// `bin/gen-mizu path` writes the file; `bin/gen-mizu --check path` exits 1 if it is not what would be written.
module gen_mizu;

static import fp.io;
static import fp.string;
static import mizu.lookup;
static import mizu.serialize;

@nogc nothrow:

/// Writes or checks the file named by the last argument.
///
/// Params:
///   argc = Argument count.
///   argv = Arguments: `[--check] path`.
///
/// Returns: 0 on success, 1 on a stale file or a failure, 2 on bad usage.
extern(C) int main(int argc, char** argv) {
	immutable checking = argc == 3 && fp.string.slice(argv[1]) == "--check";
	if (argc != 2 && !checking) {
		cast(void) fp.io.print(fp.io.Console.error, "usage: gen-mizu [--check] architectures/architecture.mizu.instructions.doir\n"); // failing either way
		return 2;
	}
	const path = fp.string.slice(argv[argc - 1]);
	fp.string.String text;
	scope(exit) fp.string.free(text);
	if (!describe(text)) {
		cast(void) fp.io.print(fp.io.Console.error, "gen-mizu: out of memory\n"); // failing either way
		return 1;
	}
	if (!checking) return fp.io.writeFile(path, fp.string.slice(text)) ? 0 : 1;
	auto existing = fp.io.readFile(path);
	immutable current = !existing.isNull && fp.string.slice(existing.get) == fp.string.slice(text);
	if (!existing.isNull) fp.string.free(existing.get);
	if (current) return 0;
	cast(void) fp.io.print(fp.io.Console.error, path, ": stale or missing; Mizu's instruction table changed, so regenerate it with `bin/gen-mizu ", path, "`\n"); // failing either way
	return 1;
}

// Appends the whole file to `text`; false on refusal.
private bool describe(ref fp.string.String text) {
	alias table = mizu.lookup.defaultLookup;
	bool ok = fp.string.concatenate(text, "// Mizu's instruction ids, written by `tools/gen_mizu.d` from `mizu.lookup.defaultLookup`; regenerate it with `bin/gen-mizu architectures/architecture.mizu.instructions.doir`, never by hand.\n"
		~ "// A Mizu binary's header carries `table_hash`, and Mizu refuses a binary whose table differs from its own (`mizu.serialize.fromBinary`).\n"
		~ "// Each id is named after its instruction in snake_case, in the namespace of its module; `architecture.mizu.doir` pastes this file.\n\n");
	ok = ok && putNumber(text, "table_hash", table.tableHash, "");
	ok = ok && putNumber(text, "format_version", mizu.serialize.binaryFormatVersion, "");
	const(char)[] open = null;
	foreach (id, ref entry; table.table) {
		const module_ = namespaceOf(entry.name);
		if (module_ != open) {
			if (open !is null) ok = ok && fp.string.concatenate(text, "}\n");
			ok = ok && fp.string.concatenate(text, "\n") && fp.string.concatenate(text, module_) && fp.string.concatenate(text, " : namespace = {\n");
			open = module_;
		}
		ok = ok && putNumber(text, mizu.lookup.unqualifiedName(entry.name), id, "\t");
	}
	return ok && fp.string.concatenate(text, "}\n");
}

// The namespace an instruction's ids go in: its module's last name, `ffi` for foreign-function instructions, or `vector` for SIMD instructions.
private const(char)[] namespaceOf(const(char)[] name) {
	const module_ = mizu.lookup.moduleOfName(name);
	if (fp.string.startsWith(module_, "mizu.ffi.")) return "ffi";
	if (fp.string.startsWith(module_, "mizu.instructions.vector.")) return "vector";
	size_t start = module_.length;
	while (start > 0 && module_[start - 1] != '.') --start;
	return module_[start .. $];
}

// Appends `indent`, `name` in snake_case (keeping acronyms like `BF16` intact), and ` : compiler.pointer_sized = <value>`; false on refusal.
private bool putNumber(ref fp.string.String text, const(char)[] name, ulong value, const(char)[] indent) {
	if (!fp.string.concatenate(text, indent)) return false;
	foreach (i, character; name) {
		immutable upper = character >= 'A' && character <= 'Z';
		immutable prevUpper = i > 0 && name[i - 1] >= 'A' && name[i - 1] <= 'Z';
		immutable nextLower = i + 1 < name.length && name[i + 1] >= 'a' && name[i + 1] <= 'z';
		if (upper && i > 0 && (!prevUpper || nextLower) && !fp.string.concatenate(text, "_")) return false;
		immutable lowered = upper ? cast(char) (character - 'A' + 'a') : character;
		if (!fp.string.concatenate(text, (&lowered)[0 .. 1])) return false;
	}
	auto number = fp.string.format(" : compiler.pointer_sized = 0x%llx\n", value);
	if (number.isNull) return false;
	scope(exit) fp.string.free(number.get);
	return fp.string.concatenate(text, fp.string.slice(number.get));
}
