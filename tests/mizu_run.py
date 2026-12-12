"""Builds each program in `tests/mizu/` with `bin/doir`, runs the Mizu binary it writes on MizuRunner, and checks its output (roadmap.md Phase 7c).

	uv run tests/mizu_run.py [program.doir...]    # default: every tests/mizu/*.doir; exits 1 on any failure

Each program says what it prints with `// expect: <text>` lines, one per line of output, in order; an output line passes if it starts with its expected text.
The runner is `$MIZU_RUNNER`, else `mizu` on `PATH`; with neither, every program is skipped, which is not a failure.
Its Mizu must have the instruction table `mizu.instructions.doir` was generated from, or it refuses the binary.
"""

import os
import pathlib
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
DOIR = ROOT / "bin" / ("doir.exe" if os.name == "nt" else "doir")


def runner():
	"""The command prefix executing a `.mizu` binary: `$MIZU_RUNNER`, `mizu` on `PATH`, or the embedded `bin/doir run` VM."""
	named = os.environ.get("MIZU_RUNNER")
	if named:
		return [named]
	found = shutil.which("mizu")
	if found:
		return [found]
	return [str(DOIR), "run"]


def expected_lines(path):
	"""The `// expect:` lines of the program at `path`, in order."""
	return [line.split("// expect:", 1)[1].strip() for line in path.read_text().splitlines() if line.startswith("// expect:")]


def check(path, mizu):
	"""Builds and runs one program; a list of problems, empty if it passed."""
	with tempfile.TemporaryDirectory() as directory:
		built = subprocess.run([str(DOIR), str(path)], cwd=directory, capture_output=True, text=True)
		if built.returncode != 0:
			return [f"{path}: the build failed (exit {built.returncode}); run `bin/doir {path}` to see why", built.stderr.strip()]
		binaries = sorted(pathlib.Path(directory).glob("*.mizu"))
		if len(binaries) != 1:
			return [f"{path}: the build wrote {len(binaries)} Mizu binaries, not one; check the program calls `compiler_impl.write_object()` once"]
		ran = subprocess.run(mizu + [str(binaries[0])], capture_output=True, text=True, timeout=60)
		if ran.returncode != 0:
			return [f"{path}: Mizu exited {ran.returncode}; check the runner's Mizu matches DOIR/mizu, which `bin/gen-mizu` read", ran.stderr.strip()]
		printed = ran.stdout.splitlines()
		expected = expected_lines(path)
		problems = []
		if len(printed) != len(expected):
			problems.append(f"{path}: printed {len(printed)} lines, and its `// expect:` lines say {len(expected)}; fix the program or its expectations")
		for number, (line, wanted) in enumerate(zip(printed, expected), 1):
			if not line.startswith(wanted):
				problems.append(f"{path}: output line {number} is `{line}`, not `{wanted}…`; fix the lowering or the expectation")
		return problems


def main(arguments):
	if not DOIR.exists():
		print(f"mizu_run: {DOIR} is missing; build it with `dub build --config=doir --compiler=ldc2`", file=sys.stderr)
		return 1
	mizu = runner()
	programs = [pathlib.Path(argument) for argument in arguments] or sorted((ROOT / "tests" / "mizu").glob("*.doir"))
	if mizu is None:
		print(f"mizu_run: skipped {len(programs)} programs; put MizuRunner's `mizu` on PATH or name it in MIZU_RUNNER to run them")
		return 0
	failed = 0
	for path in programs:
		problems = check(path.resolve(), mizu)
		failed += bool(problems)
		for problem in problems:
			print(problem)
	print(f"mizu_run: {len(programs) - failed}/{len(programs)} programs print what they expect")
	return 1 if failed else 0


if __name__ == "__main__":
	sys.exit(main(sys.argv[1:]))
