#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["pe>=0.6"]
# ///
"""DOIR+ Preprocessor: translates ergonomic DOIR+ syntax into conforming DOIR Core.

The DOIR+ grammar is `doir_plus.peg`, which extends `doir.peg`; both are loaded by `doir_grammar.py`.
DOIR+ has no operators — only function calls (prefix, `infix`, `|>` pipe) and DOIR Core call modifiers (`tail`, `inline`, `flatten`).
Each nested call, typed constant, inline block, and inline function is hoisted into a temporary declared just before the statement that uses it, and every declaration carries a `SourceInfo` pointing back at the DOIR+ source.

Usage: uv run tools/doirp.py input.doirp [-o output.doir]

    # Preprocess a DOIR+ file to stdout:
    uv run tools/doirp.py input.doirp

    # Preprocess a DOIR+ file to a specified DOIR Core output:
    uv run tools/doirp.py input.doirp -o output.doir

    # Check generated output:
    uv run tests/doir_check.py output.doir
"""

import argparse
import re
import sys

import pe

import doir_grammar

PLUS_GRAMMAR = doir_grammar.ROOT / "doir_plus.peg"

TERMINATORS = {"std.block_result", "std.return", "std.halt", "std.jump_to", "std.os.process.exit", "compiler.return", "compiler.block_result"}
VOID_STATEMENT_CALLS = {"std.if", "std.while", "std.for"}


class Value:
	"""Lowered DOIR text for an expression, its source span `(start, last)`, and kind metadata."""

	__slots__ = ("text", "span", "is_name", "is_constant", "is_block", "is_tail")

	def __init__(self, text, span, is_name=False, is_constant=False, is_block=False, is_tail=False):
		self.text, self.span = text, span
		self.is_name, self.is_constant, self.is_block, self.is_tail = is_name, is_constant, is_block, is_tail


class Statement:
	"""A lowered statement: hoisted declarations `(code, span)`, its own code and source tag, and for an expression statement its value."""

	__slots__ = ("hoists", "code", "tag", "value", "is_terminator")

	def __init__(self, hoists, code, tag, value=None, is_terminator=False):
		self.hoists, self.code, self.tag, self.value, self.is_terminator = hoists, code, tag, value, is_terminator


def parts(node):
	"""A node's children without the whitespace and comment rules between them."""
	return [child for child in node.nodes if child.name not in ("_", "wsc")]


def span_of(node):
	"""The source span `(start, last)` of `node`, its last character included."""
	return (node.pos, node.end - 1)


def merge(first, second):
	"""The smallest span covering spans `first` and `second`."""
	return (min(first[0], second[0]), max(first[1], second[1]))


def identifiers(node):
	"""Every `Path` or standalone `Identifier` node under `node`, in source order."""
	for child in node.nodes:
		if child.name in ("Path", "Identifier"):
			yield child
		else:
			yield from identifiers(child)


def is_string_literal(text):
	"""Whether constant literal `text` is a quoted or raw string literal (which must not cross `comptime_to_runtime`)."""
	return text.startswith('"')


def unwrap_primary(expr_node):
	"""If `expr_node` is a plain `primary` with no pipes, infix ops, call modifiers, or call suffixes, returns `(primary_inner, type_node)`, else `(None, None)`."""
	type_node = expr_node.child("plus_type")
	pipe_node = expr_node.child("pipe_expr")
	if pipe_node.child("pipe") is not None:
		return None, None
	infix_node = pipe_node.child("infix_expr")
	if infix_node.child("infix") is not None:
		return None, None
	call_node = infix_node.child("call_expr")
	if call_node.child("call_modifier") is not None or call_node.child("call_suffix") is not None:
		return None, None
	return parts(call_node.child("primary"))[0], type_node


class LoweringError(Exception):
	"""A DOIR+ construct with no DOIR lowering; its message names the file, line, rule tag and a hint."""


def callee(text):
	"""The name lowered call text `text` calls, or None if it is not a call."""
	stripped = text
	for prefix in ("tail ", "inline ", "flatten "):
		if stripped.startswith(prefix):
			stripped = stripped[len(prefix):]
			break
	match = re.match(r"([^\s(]+)\(", stripped)
	return match.group(1) if match else None


def is_tail_call_text(text):
	"""Whether lowered call text `text` carries the `tail` call modifier (`B-Tail`)."""
	return text.startswith("tail ")


def leading_backends_header(source):
	"""Returns a leading `// backends:` comment line from `source` if present, so `bin/doir` still discovers it."""
	for line in source.splitlines():
		stripped = line.strip()
		if not stripped:
			continue
		if stripped.startswith("// backends:"):
			return stripped
		break
	return None


class Lowering:
	"""Lowers one parsed DOIR+ file to DOIR Core, numbering the temporaries it hoists."""

	def __init__(self, source, filename, auto_runtime=True):
		self.src = source
		self.filename = filename.replace("\\", "/") if filename else "input.doirp"
		self.auto_runtime = auto_runtime
		self.count = 0
		self.in_function = 0
		self.in_type_expr = 0
		self.fn_types = [set()]

	def fresh(self, prefix):
		"""A temporary name starting `prefix` that no other call has returned."""
		name = f"{prefix}{self.count}"
		self.count += 1
		return name

	def error(self, span, message):
		"""Raises `LoweringError` anchored at `span`."""
		line, column = doir_grammar.line_at(self.src, span[0]), doir_grammar.column_at(self.src, span[0])
		raise LoweringError(f"{self.filename}:{line}:{column}: {message}")

	def tag(self, span):
		"""The `SourceInfo` pointing `span` back at the DOIR+ source."""
		source = self.src
		l1, c1 = doir_grammar.line_at(source, span[0]), doir_grammar.column_at(source, span[0])
		l2, c2 = doir_grammar.line_at(source, span[1]), doir_grammar.column_at(source, span[1])
		if l1 == l2:
			return f'<"{self.filename}":{l1}:{c1}>' if c1 == c2 else f'<"{self.filename}":{l1}:{c1}-{c2}>'
		return f'<"{self.filename}":{l1}-{l2}:{c1}-{c2}>'

	def render(self, hoists, indent=""):
		"""The lines of `hoists`, each tagged with its source and indented by `indent`."""
		return [indent + f"{code} {self.tag(span)}".replace("\n", "\n" + indent) for code, span in hoists]

	def text(self, node):
		"""The DOIR+ text `node` matched."""
		return doir_grammar.text_of(self.src, node)

	def is_known_fn_type(self, name):
		"""Whether `name` was declared as a function type alias in an enclosing scope."""
		return any(name in scope for scope in reversed(self.fn_types))

	def should_auto_runtime(self, const_text):
		"""Whether an inline constant expression `const_text` should cross `std.comptime_to_runtime_if_needed`."""
		return self.auto_runtime and self.in_function > 0 and self.in_type_expr == 0 and not is_string_literal(const_text)

	def emit_constant(self, const_text, type_str, span, hoists, for_runtime=False):
		"""Hoists a constant of `type_str`, optionally wrapping non-string constants in `std.comptime_to_runtime_if_needed`."""
		tmp = self.fresh("_c")
		hoists.append((f"{tmp} : {type_str} = {const_text}", span))
		if for_runtime and self.should_auto_runtime(const_text):
			rt = self.fresh("_r")
			hoists.append((f"{rt} : _ = std.comptime_to_runtime_if_needed({tmp})", span))
			return rt
		return tmp

	def ensure_name(self, value, hoists):
		"""A name for `value`, hoisting it into a temporary unless it already is one."""
		if value.is_name:
			return value.text
		if value.is_constant:
			return self.emit_constant(value.text, "_", value.span, hoists, for_runtime=True)
		if value.is_block:
			tmp = self.fresh("_blk")
			hoists.append((f"{tmp} : block = {value.text}", value.span))
			return tmp
		tmp = self.fresh("_t")
		hoists.append((f"{tmp} : _ = {value.text}", value.span))
		return tmp

	# -----------------------------------------------------------------------
	# Statements
	# -----------------------------------------------------------------------

	def program(self, root):
		"""The DOIR Core text of the whole file `root`."""
		lines = []
		header = leading_backends_header(self.src)
		if header is not None:
			lines.append(header)
		for node in root.children("statement"):
			stmt = self.statement(node)
			lines += self.render(stmt.hoists)
			lines.append(stmt.code if stmt.tag is None else f"{stmt.code} {stmt.tag}")
		return "\n".join(lines) + "\n"

	def statement(self, node):
		"""Lowers a statement to a `Statement`, keeping its own `SourceInfo` when it has one."""
		inner = parts(node)[0]
		if inner.name == "change_language":
			return Statement([], self.text(inner).rstrip(), None)
		end = inner.child("statement_end")
		source = end.child("SourceInfo")
		if inner.name == "expression_statement":
			hoists, value = self.expr(inner.child("expr"))
			tag = self.text(source) if source else self.tag(value.span)
			dst_type = "void" if callee(value.text) in VOID_STATEMENT_CALLS else "_"
			return Statement(hoists, f"_ : {dst_type} = {value.text}", tag, value, is_terminator=value.is_tail)
		name = inner.child("Identifier")
		name_text = self.text(name)
		vis_node = inner.child("exported")
		export = f"{self.text(vis_node).strip()} " if vis_node else ""
		form = inner.child("inferred") or inner.child("declared")
		if form.name == "inferred":
			hoists, final_type, text, span = self.decl_value(form.child("expr"), None)
			code = f"{export}{name_text} : {final_type} = {text}"
		else:
			type_inner = parts(form.child("plus_type"))[0]
			value_expr = form.child("expr")
			rhs_prim, rhs_ty = unwrap_primary(value_expr) if value_expr is not None else (None, None)
			if type_inner.name == "function_type" and rhs_prim is not None and rhs_prim.name == "plus_block" and rhs_ty is None:
				# A block bound to a function type is the function's body, so it returns rather than yields.
				hoists, type_str, type_span, prologue = self.function_type(type_inner)
				text, span = self.function_block(rhs_prim, prologue)
				code = f"{export}{name_text} : {type_str} = {text}"
				return Statement(hoists, code, self.text(source) if source else self.tag(merge(span_of(name), merge(type_span, span))))
			hoists, type_str, span = self.type(form.child("plus_type"))
			if value_expr is not None:
				if type_str == "type" and rhs_prim is not None and rhs_prim.name == "function_type" and rhs_ty is None:
					self.fn_types[-1].add(name_text)
				if self.is_known_fn_type(type_str) and rhs_prim is not None and rhs_prim.name == "plus_block" and rhs_ty is None:
					text, span = self.function_block(rhs_prim, ())
					code = f"{export}{name_text} : {type_str} = {text}"
					span = merge(span_of(name), span)
					return Statement(hoists, code, self.text(source) if source else self.tag(span))
				value_hoists, final_type, text, span = self.decl_value(value_expr, type_str)
				hoists += value_hoists
				code = f"{export}{name_text} : {final_type} = {text}"
			else:
				code = f"{export}{name_text} : {type_str}"
		span = merge(span_of(name), span)
		return Statement(hoists, code, self.text(source) if source else self.tag(span))

	def decl_value(self, expr_node, declared):
		"""Lowers the RHS `expr` of a declaration to `(hoists, type, text, span)`; `declared` is the declared type or None for `:=`."""
		prim, ty_node = unwrap_primary(expr_node)
		if prim is not None:
			if prim.name == "plus_block" and ty_node is None:
				if declared in ("type", "namespace"):
					outer_hoists, text, span = self.scope_block(prim, hoist_outside=(declared == "type"))
					return outer_hoists, declared, text, span
				text, span = self.block(prim, "std.block_result")
				return [], declared or "_", text, span
			if prim.name == "function_literal" and ty_node is None:
				hoists, fn_type, fn_span, prologue = self.function_type(prim.child("function_type"))
				text, span = self.function_body(parts(prim)[1], prologue)
				return hoists, declared or fn_type, text, merge(fn_span, span)
			if prim.name == "function_type" and ty_node is None:
				hoists, fn_type, fn_span, prologue = self.function_type(prim)
				self.bodiless(prologue)
				return hoists, declared or "type", fn_type, fn_span
			if prim.name == "Constant":
				if ty_node is not None:
					hoists, type_str, type_span = self.type(ty_node)
					return hoists, declared or type_str, self.text(prim), merge(span_of(prim), type_span)
				if declared is None:
					self.error(span_of(prim), f"V-Literal: a constant's type cannot be inferred; write it, as in `x : std.i64 = {self.text(prim)}`")
				return [], declared, self.text(prim), span_of(prim)
		if declared == "type":
			self.in_type_expr += 1
		try:
			hoists, value = self.expr(expr_node)
		finally:
			if declared == "type":
				self.in_type_expr -= 1
		# V-NoImplicitCopy: naming a binding is not copying it, so the declaration is an alias.
		return hoists, "alias" if value.is_name else declared or "_", value.text, value.span

	def function_block(self, node, prologue):
		"""Lowers a function body block with `in_function` active."""
		self.in_function += 1
		try:
			return self.block(node, "std.return", prologue)
		finally:
			self.in_function -= 1

	def function_body(self, node, prologue):
		"""Lowers a function body (`plus_block` or `expr`) to `(text, span)`, opening it with `prologue` (D-Assert)."""
		if node.name == "plus_block":
			return self.function_block(node, prologue)
		prim, ty_node = unwrap_primary(node)
		if prim is not None and prim.name == "plus_block" and ty_node is None:
			return self.function_block(prim, prologue)
		self.in_function += 1
		try:
			hoists, value = self.expr(node)
			if value.is_tail:
				lines = self.render(prologue + hoists, "\t") + [f"\t_ : _ = {value.text} {self.tag(value.span)}"]
			else:
				name = self.ensure_name(value, hoists)
				lines = self.render(prologue + hoists, "\t") + [f"\t_ : _ = std.return({name}) {self.tag(value.span)}"]
			return "{\n" + "\n".join(lines) + "\n}", value.span
		finally:
			self.in_function -= 1

	def scope_block(self, node, hoist_outside=False):
		"""Lowers a `type = { ... }` or `namespace = { ... }` declaration block without adding any `std.block_result` terminator."""
		outer_hoists = []
		lines = []
		saved_in_fn = self.in_function
		self.in_function = 0
		self.fn_types.append(set())
		try:
			for child in node.children("statement"):
				stmt = self.statement(child)
				if hoist_outside:
					outer_hoists += stmt.hoists
				else:
					lines += self.render(stmt.hoists, "\t")
				lines.append("\t" + (stmt.code if stmt.tag is None else f"{stmt.code} {stmt.tag}").replace("\n", "\n\t"))
		finally:
			self.fn_types.pop()
			self.in_function = saved_in_fn
		if not lines:
			return outer_hoists, "{}", span_of(node)
		return outer_hoists, "{\n" + "\n".join(lines) + "\n}", span_of(node)

	def block(self, node, terminator, prologue=()):
		"""Lowers a block to `(text, span)`, opening it with `prologue`.
A trailing expression becomes the block's `terminator` call, and a block not ending in a terminator gets `terminator(std.nothing)` (WF-Term)."""
		self.fn_types.append(set())
		try:
			lines = self.render(prologue, "\t")
			statements = node.children("statement")
			last_terminated = False
			for i, child in enumerate(statements):
				stmt = self.statement(child)
				lines += self.render(stmt.hoists, "\t")
				code = stmt.code
				is_last = i == len(statements) - 1
				if is_last and stmt.value is not None and not stmt.is_terminator and callee(stmt.value.text) not in TERMINATORS:
					hoists = []
					name = self.ensure_name(stmt.value, hoists)
					lines += self.render(hoists, "\t")
					code = f"_ : _ = {terminator}({name})"
					last_terminated = True
				elif is_last and (stmt.is_terminator or (code.startswith("_ : _ = ") and (callee(code[len("_ : _ = "):]) in TERMINATORS or is_tail_call_text(code[len("_ : _ = "):])))):
					last_terminated = True
				lines.append("\t" + (code if stmt.tag is None else f"{code} {stmt.tag}").replace("\n", "\n\t"))
			if not last_terminated:
				lines.append(f"\t_ : _ = {terminator}(std.nothing) {self.tag((node.end - 1, node.end - 1))}")
			return "{\n" + "\n".join(lines) + "\n}", span_of(node)
		finally:
			self.fn_types.pop()

	# -----------------------------------------------------------------------
	# Types
	# -----------------------------------------------------------------------

	def type(self, node):
		"""Lowers a type to `(hoists, text, span)`; a constructed type call is hoisted into a `type` temporary."""
		self.in_type_expr += 1
		try:
			inner = parts(node)[0]
			if inner.name == "function_type":
				hoists, text, span, prologue = self.function_type(inner)
				self.bodiless(prologue)
				return hoists, text, span
			if inner.name == "type_call":
				hoists, call_args = self.call_args(inner.child("call_suffix"))
				tmp = self.fresh("_t_type")
				hoists.append((f"{tmp} : type = {self.text(inner.child('Path'))}({', '.join(call_args)})", span_of(inner)))
				return hoists, tmp, span_of(inner)
			return [], self.text(inner), span_of(inner)
		finally:
			self.in_type_expr -= 1

	def bodiless(self, prologue):
		"""Raises `LoweringError` if a function type with no body has a `prologue` to assert."""
		if prologue:
			self.error(prologue[-1][1], "D-Assert: this type is built from a parameter, and a function type without a body has nowhere to assert it; give the function a body, or take the parameter as a `deduced type` and assert its type where the function is defined")

	def dependent_type(self, node, owner, prologue):
		"""Lowers constructed type `node`, built from a parameter in `scope`, to a fresh deduced parameter, appending to `prologue` the assertion that solves it (D-Assert)."""
		self.in_type_expr += 1
		try:
			hoists, call_args = self.call_args(node.child("call_suffix"))
		finally:
			self.in_type_expr -= 1
		parameter, built, condition, message = self.fresh("_t_type"), self.fresh("_t_type"), self.fresh("_c"), self.fresh("_c")
		span, former = span_of(node), self.text(node.child("Path"))
		prologue += hoists + [
			(f"{built} : type = {former}({', '.join(call_args)})", span),
			(f"{condition} : std.u1 = std.types.is_same_type({parameter}, {built})", span),
			(f'{message} : std.null_terminated_string = "D-Assert: {owner} has a type {former} did not build; give it one that {former} built"', span),
			(f"_ : void = std.diagnostics.assert({condition}, {message})", span),
		]
		return parameter

	def function_type(self, node, scope=frozenset()):
		"""Lowers a function type to `(hoists, text, span, prologue)`, hoisting each parameter's constructed type."""
		hoists, parameters, prologue, leading = [], [], [], []
		names = set(scope)

		def dependent(type_node):
			"""Returns the type call inside `type_node` when it is built from a parameter in scope, else None."""
			inner = parts(type_node)[0]
			return inner if inner.name == "type_call" and any(self.text(i).split(".")[0] in names for i in identifiers(inner)) else None

		for param_node in node.children("plus_parameter"):
			name = self.text(param_node.child("Identifier"))
			if param_node.child("deduced"):
				parameters.append(f"{name} : deduced type")
				names.add(name)
				continue
			type_node = param_node.child("plus_type")
			call = dependent(type_node)
			if call:
				parameter = self.dependent_type(call, f"`{name}`", prologue)
				parameters.append(f"{parameter} : deduced type")
				type_str = parameter
			elif parts(type_node)[0].name == "function_type":
				type_hoists, type_str, _, inner_prologue = self.function_type(parts(type_node)[0], names)
				self.bodiless(inner_prologue)
				hoists += type_hoists
			else:
				type_hoists, type_str, _ = self.type(type_node)
				hoists += type_hoists
			default = param_node.child("Constant") or param_node.child("Path")
			parameters.append(f"{name} : {type_str}" + (f" = {self.text(default)}" if default else ""))
			names.add(name)
		return_node = node.child("plus_type")
		return_str = None
		if return_node:
			call = dependent(return_node)
			if call:
				# D-Return: the return type is a leading deduced parameter, solved from the destination.
				return_str = self.dependent_type(call, "the return value", prologue)
				leading.append(f"{return_str} : deduced type")
			elif parts(return_node)[0].name == "function_type":
				ret_hoists, return_str, _, inner_prologue = self.function_type(parts(return_node)[0], names)
				self.bodiless(inner_prologue)
				hoists += ret_hoists
			else:
				ret_hoists, return_str, _ = self.type(return_node)
				hoists += ret_hoists
		text = f"({', '.join(leading + parameters)})" + (f" -> {return_str}" if return_str else "")
		return hoists, text, span_of(node), prologue

	# -----------------------------------------------------------------------
	# Expressions
	# -----------------------------------------------------------------------

	def expr(self, node):
		"""Lowers an expression to `(hoists, Value)`; a typed one is hoisted into a temporary of that type."""
		hoists, value = self.pipe_expr(node.child("pipe_expr"))
		type_node = node.child("plus_type")
		if type_node:
			type_hoists, type_str, type_span = self.type(type_node)
			hoists += type_hoists
			span = merge(value.span, type_span)
			if value.is_constant:
				tmp = self.emit_constant(value.text, type_str, span, hoists, for_runtime=True)
			else:
				tmp = self.fresh("_blk" if value.is_block else "_t")
				hoists.append((f"{tmp} : {type_str} = {value.text}", span))
			value = Value(tmp, span, is_name=True)
		return hoists, value

	def pipe_expr(self, node):
		"""Lowers `x |> [mod] f(y)` to `(hoists, Value)` as `[mod] f(x, y)`."""
		hoists, left = self.infix_expr(node.child("infix_expr"))
		for pipe in node.children("pipe"):
			call_args = [self.ensure_name(left, hoists)]
			mod_node = pipe.child("call_modifier")
			mod_prefix = f"{self.text(mod_node).strip()} " if mod_node else ""
			fn = pipe.child("Path")
			end = span_of(fn)
			call = pipe.child("call_suffix")
			if call:
				arg_hoists, more = self.call_args(call)
				hoists += arg_hoists
				call_args += more
				end = span_of(call)
			left = Value(
				f"{mod_prefix}{self.text(fn)}({', '.join(call_args)})",
				merge(left.span, end),
				is_tail=(mod_prefix == "tail "),
			)
		return hoists, left

	def infix_expr(self, node):
		"""Lowers `a `op` b` to `(hoists, Value)` as `op(a, b)`, left to right."""
		hoists, left = self.call_expr(node.child("call_expr"))
		for infix in node.children("infix"):
			right_hoists, right = self.call_expr(infix.child("call_expr"))
			hoists += right_hoists
			left_name = self.ensure_name(left, hoists)
			right_name = self.ensure_name(right, hoists)
			left = Value(f"{self.text(infix.child('Path'))}({left_name}, {right_name})", merge(left.span, right.span))
		return hoists, left

	def call_expr(self, node):
		"""Lowers `[tail|inline|flatten] f(a)(b)` to `(hoists, Value)`, naming each callee."""
		mod_node = node.child("call_modifier")
		mod_prefix = f"{self.text(mod_node).strip()} " if mod_node else ""
		hoists, value = self.primary(node.child("primary"))
		calls = node.children("call_suffix")
		if mod_prefix and not calls:
			self.error(span_of(node), f"DOIR+: call modifier `{mod_prefix.strip()}` requires a call")
		for i, call in enumerate(calls):
			if value.is_tail:
				self.error(span_of(call), "DOIR+: `tail` call cannot be followed by another call")
			arg_hoists, argument_names = self.call_args(call)
			hoists += arg_hoists
			fn = self.ensure_name(value, hoists)
			prefix = mod_prefix if i == 0 else ""
			value = Value(
				f"{prefix}{fn}({', '.join(argument_names)})",
				merge(value.span, span_of(call)),
				is_tail=(prefix == "tail "),
			)
		return hoists, value

	def call_args(self, suffix_node):
		"""Lowers every argument `expr` inside `call_suffix` to `(hoists, names)` (WF-Arg)."""
		hoists, names = [], []
		for arg_expr in suffix_node.children("expr") if suffix_node else []:
			expr_hoists, value = self.expr(arg_expr)
			hoists += expr_hoists
			names.append(self.ensure_name(value, hoists))
		return hoists, names

	def primary(self, node):
		"""Lowers a primary expression to `(hoists, Value)`."""
		inner = parts(node)[0]
		if inner.name == "function_literal":
			hoists, fn_type, fn_span, prologue = self.function_type(inner.child("function_type"))
			text, span = self.function_body(parts(inner)[1], prologue)
			tmp = self.fresh("_fn")
			span = merge(fn_span, span)
			hoists.append((f"{tmp} : {fn_type} = {text}", span))
			return hoists, Value(tmp, span, is_name=True)
		if inner.name == "function_type":
			hoists, text, span, prologue = self.function_type(inner)
			self.bodiless(prologue)
			return hoists, Value(text, span)
		if inner.name == "paren_expr":
			hoists, value = self.expr(inner.child("expr"))
			return hoists, Value(value.text, span_of(inner), value.is_name, value.is_constant, value.is_block, value.is_tail)
		if inner.name == "plus_block":
			text, span = self.block(inner, "std.block_result")
			return [], Value(text, span, is_block=True)
		return [], Value(self.text(inner), span_of(inner), is_name=inner.name in ("Path", "Identifier"), is_constant=inner.name == "Constant")


def preprocess(source, filename="", auto_runtime=True):
	"""Translates DOIR+ `source` to DOIR Core text.
Raises `pe.ParseError` on a syntax error, which `doir_grammar.syntax_error` formats, and `LoweringError` on a construct DOIR cannot express."""
	parser = doir_grammar.load(PLUS_GRAMMAR, doir_grammar.GRAMMAR)
	return Lowering(source, filename, auto_runtime=auto_runtime).program(doir_grammar.parse(parser, source))


def main():
	"""Preprocesses the file named on the command line; returns 0 on success, 1 if it cannot be read, does not parse or cannot be lowered."""
	parser = argparse.ArgumentParser(description="DOIR+ Preprocessor to standard DOIR Core")
	parser.add_argument("input", help="Input .doirp file")
	parser.add_argument("-o", "--output", help="Output .doir file (default: stdout)")
	parser.add_argument("--no-auto-runtime", action="store_true", help="Do not wrap inline numeric constants in `std.comptime_to_runtime_if_needed`")
	options = parser.parse_args()

	try:
		with open(options.input, "r", encoding="utf-8") as handle:
			source = handle.read()
	except OSError as exc:
		print(f"{options.input}: cannot read: {exc.strerror}; check that the path names a readable file", file=sys.stderr)
		return 1
	try:
		out_code = preprocess(source, filename=options.input, auto_runtime=not options.no_auto_runtime)
	except pe.ParseError as exc:
		print(f"{options.input}: {doir_grammar.syntax_error(source, exc)}", file=sys.stderr)
		return 1
	except pe.Error as exc:
		print(doir_grammar.grammar_error(exc), file=sys.stderr)
		return 1
	except LoweringError as exc:
		print(exc, file=sys.stderr)
		return 1

	if options.output:
		with open(options.output, "w", encoding="utf-8") as handle:
			handle.write(out_code)
	else:
		sys.stdout.write(out_code)
	return 0


if __name__ == "__main__":
	sys.exit(main())
