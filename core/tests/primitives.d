/// The machine primitives' runner for `tests/primitives.py` (`roadmap.md` Phase 5), built by the `primitives` configuration as `bin/doir-core-primitives`: test tooling, not library API.
/// It reads one case per line from the file it is given, `operation width signed float a b` with the operands in hexadecimal, and prints `status bits` for each, the bits in hexadecimal.
/// `operation` is a `doir.core.primitives.Operation` member, `overflow:` and a member for an overflow test, or `convert:width:signed:float` for a conversion of `a` to that type.
///
///     doir-core-primitives cases.txt
module primitives;

static import doir.core.primitives;
static import fp.io;
static import fp.string;
static import fp.string.numbers;

@nogc nothrow:

// The next space-separated field of `line` from `at`, advancing past it.
private const(char)[] field(const(char)[] line, ref size_t at) {
	while (at < line.length && line[at] == ' ') ++at;
	immutable start = at;
	while (at < line.length && line[at] != ' ') ++at;
	return line[start .. at];
}

private ulong hexadecimal(const(char)[] text) {
	ulong value = 0;
	foreach (character; text) value = value << 4 | (character <= '9' ? character - '0' : (character | 0x20) - 'a' + 10);
	return value;
}

private ulong decimal(const(char)[] text) {
	ulong value = 0;
	foreach (character; text) value = value * 10 + (character - '0');
	return value;
}

private bool operationNamed(const(char)[] name, ref doir.core.primitives.Operation operation) {
	foreach (member; __traits(allMembers, doir.core.primitives.Operation))
		if (name == member) {
			operation = __traits(getMember, doir.core.primitives.Operation, member);
			return true;
		}
	return false;
}

// Evaluates one case line; false if it cannot be read.
private bool run(const(char)[] line) {
	size_t at = 0;
	const name = field(line, at);
	immutable number = doir.core.primitives.Number(decimal(field(line, at)), field(line, at) == "1", field(line, at) == "1");
	immutable left = hexadecimal(field(line, at)), right = hexadecimal(field(line, at));
	doir.core.primitives.Answer answer;
	doir.core.primitives.Operation operation;
	if (fp.string.startsWith(name, "convert:")) {
		size_t inner = 8;
		ulong[3] parts;
		foreach (ref part; parts) {
			immutable start = inner;
			while (inner < name.length && name[inner] != ':') ++inner;
			part = decimal(name[start .. inner]);
			++inner;
		}
		answer = doir.core.primitives.convert(number, doir.core.primitives.Number(parts[0], parts[1] == 1, parts[2] == 1), left);
	} else if (fp.string.startsWith(name, "overflow:") && operationNamed(name[9 .. $], operation)) answer = doir.core.primitives.wouldOverflow(operation, number, left, right);
	else if (operationNamed(name, operation)) answer = doir.core.primitives.evaluate(operation, number, left, right);
	else return false;
	char[fp.string.numbers.maxHexSize] buffer;
	return !fp.io.print(cast(int) answer.status, ' ', fp.string.numbers.formatHex(answer.bits, buffer), '\n').isNull;
}

extern(C) int main(int argc, char** argv) {
	if (argc != 2) return 2;
	auto text = fp.io.readFile(fp.string.slice(argv[1]));
	if (text.isNull) return 2;
	scope(exit) fp.string.free(text.get);
	const all = fp.string.slice(text.get);
	size_t start = 0;
	foreach (i, character; all)
		if (character == '\n') {
			if (!run(all[start .. i])) return 1;
			start = i + 1;
		}
	return 0;
}
