#!/usr/bin/env python3
"""Checks DDoc against AGENTS.md: every `---` example compiles and passes under -betterC, and every public definition is documented, with an example if it is a function.

Each example becomes a unittest in a generated module that imports only the module it documents, as a user would: outside the module's package, unless it documents a `package` definition.
`#line` directives point failures back at the example's line in the source.

A module defining `main` is checked but not compiled into the doctest binary, which has its own `main`, and `main` needs no example.

Import paths and libraries for the dub dependencies (libECRS, libdiagnose and theirs) come from `dub describe`.

Usage: python3 tools/doctest.py [-I dir]... [file.d]...   (default sources: source/**/*.d; -I adds further import paths; set DC to use a compiler other than ldc2)
"""
import glob, os, re, subprocess, sys

entry = re.compile(r'^extern\s*\(C\)\s*int\s+main\s*\(', re.M)

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
out = os.path.join(root, 'bin', 'doctest')
compiler = os.environ.get('DC', 'ldc2')
exe = os.path.join(out, 'doctests' + ('.exe' if os.name == 'nt' else ''))


def ddoc_blocks(lines):
	"""Yields (end, body) for each DDoc comment: the index of the line after it, and its (line number, text) pairs."""
	i = 0
	while i < len(lines):
		stripped = lines[i].strip()
		if stripped.startswith('///'):
			body = []
			while i < len(lines) and lines[i].strip().startswith('///'):
				text = lines[i].strip()[3:]
				body.append((i + 1, text[1:] if text.startswith(' ') else text))
				i += 1
			yield i, body
		elif stripped.startswith('/**') and not stripped.startswith('/**/'):
			body = []
			first = stripped[3:]
			if first.endswith('*/'):
				yield i + 1, [(i + 1, first[:-2].strip())]
				i += 1
				continue
			if first.strip():
				body.append((i + 1, first.strip()))
			i += 1
			while i < len(lines) and '*/' not in lines[i]:
				body.append((i + 1, re.sub(r'^\s*\*\s?', '', lines[i])))
				i += 1
			yield i + 1, body
		else:
			i += 1


literal = re.compile(r'"(?:[^"\\]|\\.)*"|`[^`]*`|\'(?:[^\'\\]|\\.)\'')


def code_of(line):
	"""`line` without its string and character literals and its `//` comment, whose braces are not code."""
	return literal.sub('""', line).split('//')[0]


def is_function(declaration):
	"""Whether the declaration line `declaration` declares a function or template, which needs an example."""
	if declaration.startswith(('struct', 'enum', 'alias', 'module', 'package struct', 'package enum')):
		return declaration.startswith('struct') and '(' in declaration.split('{')[0]
	if '=' in declaration.split('(')[0]:
		return False
	return declaration.startswith(('mixin template', 'pragma(inline')) or bool(
		re.match(r'(package\s+|extern\s*\(C\)\s*)?[\w!().\[\]* ]+?\s+\w+(\([^)]*\))?\(', declaration))


def check(path, lines, problems, examples):
	"""Appends each documentation problem in the file `lines` to `problems`, and each of its examples to `examples` as `(line, code, package)`."""
	documented = set()
	for end, body in ddoc_blocks(lines):
		j = end
		while j < len(lines) and not lines[j].strip():
			j += 1
		documented.add(j)
		declaration = lines[j].strip() if j < len(lines) else ''
		k = j
		while k < len(lines) and lines[k].strip().startswith('pragma('):
			k += 1
		package = k < len(lines) and lines[k].strip().startswith('package')
		found = []
		code = None
		for line, text in body:
			if text.strip() == '---':
				if code is None:
					code = (line + 1, [], package)
				else:
					found.append(code)
					code = None
			elif code is not None:
				code[1].append(text)
		ditto = any(text.strip().lower().startswith('ditto') for _, text in body)
		if not package and is_function(declaration) and not found and not ditto and not entry.match(declaration):
			problems.append(f'{path}:{j + 1}: documented without an example: {declaration}; add an `Examples:` section with a `---` block')
		examples += found

	# A top-level declaration with no DDoc directly above it (past any pragma).
	skip = ('//', '/*', '*', 'import', 'static import', 'public import', 'module', 'unittest', '}', '@nogc', 'version',
		'private', 'else', '{', '~', '"', ')', ';', 'pragma(inline', 'shared static')
	depth = 0
	for k, line in enumerate(lines):
		stripped = line.strip()
		if depth == 0 and stripped and not stripped.startswith(skip) and re.match(r'[\w(]', stripped) and k not in documented:
			previous = k - 1
			while previous >= 0 and lines[previous].strip().startswith('pragma('):
				previous -= 1
			above = lines[previous].strip() if previous >= 0 else ''
			if not (above.startswith('///') or above.endswith('*/')):
				problems.append(f'{path}:{k + 1}: undocumented: {stripped}; add a DDoc comment above it')
		code = code_of(line)
		# Brackets and parens too, so multi-line initializers and template argument lists are not taken for declarations.
		depth += code.count('{') + code.count('[') + code.count('(') - code.count('}') - code.count(']') - code.count(')')


def dub_describe(data, package=None):
	"""Returns the lines `dub describe` prints for `data` (such as import-paths or libs) over `package` (or the root package)."""
	command = ['dub', 'describe'] + ([package] if package else []) + ['-c', 'unittest', '--compiler=' + compiler, '--data=' + data, '--data-list']
	result = subprocess.run(command, cwd=root, capture_output=True, text=True)
	if result.returncode != 0:
		sys.exit(f'doctest: dub describe failed; fix the dub error below, then run again:\n{result.stderr}')
	return [line for line in result.stdout.split('\n') if line]


def modules_in(sources):
	"""The module name each file of `sources` declares."""
	return [re.search(r'^module\s+([\w.]+);', open(path, encoding='utf-8').read(), re.M).group(1) for path in sources]


def add_readme_examples(generated, reachable):
	"""Extracts fenced ```d blocks from README.md into generated test modules (running main() blocks and compiling module blocks)."""
	readme = os.path.join(root, 'README.md')
	if not os.path.isfile(readme):
		return
	text = open(readme, encoding='utf-8').read()
	main_re = re.compile(r'\bextern\s*\(\s*C\s*\)\s+int\s+main\s*\(\s*\)')
	module_re = re.compile(r'^\s*module\s+([\w.]+)\s*;', re.M)
	for k, match in enumerate(re.finditer(r'^```d\b[^\n]*\n(.*?)^```', text, re.M | re.S)):
		line = text[:match.start()].count('\n') + 2
		code = match.group(1)
		if module_re.search(code):
			lines = code.splitlines()
			idx = next(i for i, item in enumerate(lines) if module_re.match(item))
			lines.insert(idx + 1, f'#line {line + idx + 1} "README.md"')
			open(os.path.join(out, f'doctest_readme_{k}.d'), 'w', encoding='utf-8').write('\n'.join(lines) + '\n')
		elif main_re.search(code):
			name = f'doctest_readme_{k}'
			generated.append(name)
			rewritten = main_re.sub('int doctest_readme_main()', code, count=1)
			body = [f'module {name};', f'#line {line} "README.md"', rewritten.rstrip(),
				f'#line {200000 + 1000 * k} "doctest"', 'unittest {', '\tassert(doctest_readme_main() == 0);', '}']
			open(os.path.join(out, name + '.d'), 'w', encoding='utf-8').write('\n'.join(body) + '\n')
		else:
			name = f'doctest_readme_{k}'
			generated.append(name)
			body = [f'module {name};'] + [f'static import {module_name};' for module_name in reachable]
			body += [f'#line {200000 + 1000 * k} "doctest"', 'unittest {', f'#line {line} "README.md"', code.rstrip(), '}']
			open(os.path.join(out, name + '.d'), 'w', encoding='utf-8').write('\n'.join(body) + '\n')


def run_suite(sources, includes, package=None, include_readme=True):
	"""Checks and executes all doctests for one source list and dub package; returns 0 on success."""
	os.makedirs(out, exist_ok=True)
	for old in glob.glob(os.path.join(out, '*.d')):
		os.remove(old)

	modules = []
	problems = []
	generated = []
	compiled = [path for path in sources if not entry.search(open(path, encoding='utf-8').read())]
	for path in sources:
		text = open(path, encoding='utf-8').read()
		module = re.search(r'^module\s+([\w.]+);', text, re.M).group(1)
		modules.append(module)
		relative = os.path.relpath(path, root).replace(os.sep, '/')
		examples = []
		check(relative, text.split('\n'), problems, examples)
		pkg = module.split('.')[0]
		for inside in (False, True):
			chosen = [(line, code) for line, code, is_package in examples if is_package == inside]
			if not chosen:
				continue
			name = (pkg + '.' if inside else '') + 'doctest_' + module.replace('.', '_')
			generated.append(name)
			body = [f'module {name};', f'import {module};']
			body += [f'static import {module_name};' for module_name in modules_in(compiled) if module_name not in (module, pkg)]
			for k, (line, code) in enumerate(chosen):
				# A distinct line per unittest keeps their generated names apart.
				body.append(f'#line {100000 + 1000 * k} "doctest"')
				body.append('unittest {')
				body.append(f'#line {line} "{relative}"')
				body += code
				body.append('}')
			open(os.path.join(out, name.replace('.', '_') + '.d'), 'w', encoding='utf-8').write('\n'.join(body) + '\n')

	if include_readme:
		add_readme_examples(generated, modules_in(compiled))
	runner = ['module doctest_runner;', 'import core.stdc.stdio : printf;']
	runner += [f'static import {name};' for name in generated]
	runner += ['extern(C) int main() {', '\tint total = 0;']
	runner += [f'\tforeach (test; __traits(getUnitTests, {name})) {{ test(); ++total; }}' for name in generated]
	label = f'doctest ({package})' if package else 'doctest'
	runner += [f'\tprintf("{label}: all %d examples passed.\\n", total);', '\treturn 0;', '}']
	open(os.path.join(out, 'doctest_runner.d'), 'w', encoding='utf-8').write('\n'.join(runner) + '\n')

	for problem in problems:
		print(problem)

	suite_includes = list(includes) + dub_describe('import-paths', package)
	libs = ['-L-l' + lib for lib in dub_describe('libs', package)]
	command = [compiler, '-betterC', '-checkaction=C', '-unittest', '-O', '-i'] + libs + ['-I' + inc for inc in suite_includes] + [
		'-I' + os.path.join(root, 'source'), '-of=' + exe] + compiled + sorted(
		glob.glob(os.path.join(out, '*.d')))
	if subprocess.run(command, cwd=root).returncode != 0:
		return 1
	if subprocess.run([exe], cwd=root).returncode != 0:
		return 1
	if problems:
		print(f'{label}: {len(problems)} documentation problems')
		return 1
	return 0


def main(argv):
	"""Checks the sources named in `argv`, or `source/**/*.d` plus backend subpackages; returns 0 on success."""
	includes, sources = [], []
	package = None
	i = 1
	while i < len(argv):
		if argv[i] == '--package' and i + 1 < len(argv):
			package = argv[i + 1]
			i += 2
		elif argv[i].startswith('-I'):
			includes.append(argv[i][2:] or argv[i + 1])
			i += 1 if argv[i][2:] else 2
		else:
			sources.append(argv[i])
			i += 1
	if sources or package:
		if not sources:
			sub = package.lstrip(':')
			sources = sorted(glob.glob(os.path.join(root, 'backends', sub, 'source', '**', '*.d'), recursive=True))
		return run_suite(sources, includes, package=package, include_readme=(package is None))
	core_sources = sorted(glob.glob(os.path.join(root, 'source', '**', '*.d'), recursive=True))
	if run_suite(core_sources, includes, package=None, include_readme=True) != 0:
		return 1
	for sub in ('x64', 'mizu'):
		sub_sources = sorted(glob.glob(os.path.join(root, 'backends', sub, 'source', '**', '*.d'), recursive=True))
		if sub_sources and run_suite(sub_sources, includes, package=':' + sub, include_readme=False) != 0:
			return 1
	return 0


if __name__ == '__main__':
	sys.exit(main(sys.argv))
