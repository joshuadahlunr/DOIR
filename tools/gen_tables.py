#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["pe>=0.6"]
# ///
"""Generates DOIRcore's `core/source/doir/core/syntax/tables.d` from `doir.peg`: the code point ranges of `UnicodeIdentifierStart`, `UnicodeIdentifierContinue` and the non-newline whitespace of `wsc`, and the words of `Keywords`, so the lexer matches the grammar exactly (`roadmap.md` Phase 2).

Usage: uv run tools/gen_tables.py            # rewrite the module
    uv run tools/gen_tables.py --check    # exit 1 if the module is out of date
"""

import pathlib
import sys

import pe
import pe.operators

ROOT = pathlib.Path(__file__).resolve().parent.parent
GRAMMAR = ROOT / "doir.peg"
OUTPUT = ROOT / "core" / "source" / "doir" / "core" / "syntax" / "tables.d"


def classes(operator, out):
	"""Collects the (first, last) code point ranges of every character class under `operator`."""
	if operator.op == pe.operators.Operator.CLS:
		for first, last in operator.args[0]:
			out.append((ord(first), ord(last if last is not None else first)))
		return
	for operand in operator.args:
		if isinstance(operand, list):
			for item in operand:
				if hasattr(item, "op"):
					classes(item, out)
		elif hasattr(operand, "op"):
			classes(operand, out)


def literals(operator, out):
	"""Collects the string of every literal under `operator`."""
	if operator.op == pe.operators.Operator.LIT:
		out.append(operator.args[0])
		return
	for operand in operator.args:
		if isinstance(operand, list):
			for item in operand:
				if hasattr(item, "op"):
					literals(item, out)
		elif hasattr(operand, "op"):
			literals(operand, out)


def merged(ranges):
	"""`ranges` sorted, with overlapping and adjacent ranges joined."""
	out = []
	for first, last in sorted(ranges):
		if out and first <= out[-1][1] + 1:
			out[-1] = (out[-1][0], max(out[-1][1], last))
		else:
			out.append((first, last))
	return out


def table(name, doc, ranges):
	"""The D declaration of the range table `name`, documented by `doc`."""
	rows = "".join(f"\t[0x{first:X}, 0x{last:X}],\n" for first, last in ranges)
	return f"/// {doc}\nimmutable uint[2][{len(ranges)}] {name} = [\n{rows}];\n"


def generate():
	"""The text of `tables.d` for the current `doir.peg`.
Raises `pe.Error` if the grammar does not compile."""
	definitions = pe.compile(GRAMMAR.read_text(encoding="utf-8"), ignore=None, flags=pe.NONE).grammar.definitions
	start, cont, space, words = [], [], [], []
	classes(definitions["UnicodeIdentifierStart"], start)
	classes(definitions["UnicodeIdentifierContinue"], cont)
	classes(definitions["wsc"], space)
	literals(definitions["Keywords"], words)
	# `wsc` also matches comments, which are not classes; newlines are `Terminator`s, never in `wsc`.
	assert all(code not in (0x0A, 0x0D) for span in space for code in span)
	keywords = "".join(f'\t"{word}",\n' for word in words)
	return (
		"/// Character tables generated from `doir.peg` by `tools/gen_tables.py`; do not edit.\n"
		"/// Each table is sorted, non-overlapping inclusive code point ranges, searched by `doir.core.syntax.lexer`.\n"
		"module doir.core.syntax.tables;\n\n"
		+ table("identifierStart", "`UnicodeIdentifierStart`.", merged(start)) + "\n"
		+ table("identifierContinue", "`UnicodeIdentifierContinue`.", merged(cont)) + "\n"
		+ table("whitespace", "The whitespace of `wsc`, which `_` extends with the newlines.", merged(space)) + "\n"
		+ f"/// The words of `Keywords`, none of which is an `Identifier`.\nimmutable string[{len(words)}] keywords = [\n{keywords}];\n"
	)


def main():
	"""Rewrites `tables.d`, or with `--check` compares it; returns 1 if the check finds it out of date."""
	text = generate()
	if "--check" in sys.argv[1:]:
		current = OUTPUT.read_text(encoding="utf-8") if OUTPUT.exists() else ""
		if current != text:
			print(f"{OUTPUT.relative_to(ROOT)} is out of date with doir.peg; run `uv run tools/gen_tables.py` to regenerate it", file=sys.stderr)
			return 1
		return 0
	OUTPUT.parent.mkdir(parents=True, exist_ok=True)
	OUTPUT.write_text(text, encoding="utf-8")
	return 0


if __name__ == "__main__":
	sys.exit(main())
