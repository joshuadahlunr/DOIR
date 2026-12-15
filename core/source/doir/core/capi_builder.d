/// C99 programmatic IR builder API (`doir_builder_*`, matching `include/doir_core.h`, `IR-Build`, `IR-Invariants`, `IR-Clone`, `CFG-Edge`).
/// Delegates every operation to `doir.core.ir_builder` through `doir.core.capi.ContextOps`, working identically across **Mizu JIT**, **Core JIT**, and **Full JIT**.
///
/// Examples:
/// ---
/// assert(doir_builder_root(null) == invalidEntityHandle);
/// assert(doir_builder_lookup(null, "std.u64") == invalidEntityHandle);
/// ---
module doir.core.capi_builder;

static import doir.core.capi;
static import doir.core.components.ast;
static import doir.core.evaluation;
static import doir.core.ir_builder;
static import doir.core.strings;
static import doir.core.types;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;

@nogc nothrow:

/// Entity handle type exchanged across the C99 programmatic IR builder API (`doir_entity_t`).
alias DoirEntity = uint;

/// Sentinel invalid entity handle (`invalidEntityHandle`).
enum DoirEntity invalidEntityHandle = 0;


// --- lifecycle and symbol lookup ---------------------------------------------

/// Returns the active program root block entity of `context`, creating an empty builder program root if none has been loaded yet (`IR-Build`).
///
/// Params:
///   context = Active DOIR context.
///
/// Returns: Program root entity handle, or `invalidEntityHandle` on invalid handle or allocation refusal.
///
/// Examples:
/// ---
/// assert(doir_builder_root(null) == invalidEntityHandle);
/// ---
export extern(C) DoirEntity doir_builder_root(doir.core.capi.DoirContext* context) @trusted {
	if (context is null || context.ops is null || context.ops.builderRoot is null) return invalidEntityHandle;
	return cast(DoirEntity) context.ops.builderRoot(context);
}

/// Resolves a dotted entity path (such as `"std.u64"`, `"std.integer.add"`, `"std.return"`, or `"compiler.pointer_sized"`) across `context`'s levels, following aliases.
///
/// Params:
///   context = Active DOIR context.
///   path = NUL-terminated dotted path.
///
/// Returns: Resolved entity handle, or `invalidEntityHandle` if not found.
///
/// Examples:
/// ---
/// assert(doir_builder_lookup(null, "std.u64") == invalidEntityHandle);
/// ---
export extern(C) DoirEntity doir_builder_lookup(doir.core.capi.DoirContext* context, const(char)* path) @trusted {
	auto evaluation = evaluationOf(context);
	if (evaluation is null || path is null || path[0] == '\0' || evaluation.strings is null) return invalidEntityHandle;
	const full = fp.string.slice(path);
	foreach (level; fp.dynarray.slice(evaluation.levels)) {
		immutable found = lookupPathInBlock(*evaluation, level, full);
		if (found != ecrs.registry.invalidEntity) return cast(DoirEntity) found;
	}
	return invalidEntityHandle;
}

/// Evaluates programmatically built declarations on the active program root and refreshes diagnostics and JIT slots so functions can be called via `doir_call` / `doir_address_of` (`IR-Build`).
///
/// Params:
///   context = Active DOIR context.
///
/// Returns: `DoirStatus` result code.
///
/// Examples:
/// ---
/// static import doir.core.capi;
/// assert(doir_builder_finish(null) == doir.core.capi.DoirStatus.DOIR_ERR_INVALID_ARG);
/// ---
export extern(C) int doir_builder_finish(doir.core.capi.DoirContext* context) @trusted {
	if (context is null || context.ops is null || context.ops.builderFinish is null)
		return doir.core.capi.DoirStatus.DOIR_ERR_INVALID_ARG;
	return context.ops.builderFinish(context);
}


// --- declaration and statement builders --------------------------------------

/// Creates a new `block` declaration inside `parent` before `insert_before` (or appended when `invalidEntityHandle`) (`IR-Build`).
///
/// Params:
///   context = Active DOIR context.
///   parent = Enclosing block or namespace entity.
///   insert_before = Sibling entity to insert before, or `invalidEntityHandle` to append.
///   name = Optional NUL-terminated declaration name (may be null).
///
/// Returns: Newly created block entity, or `invalidEntityHandle` on failure.
///
/// Examples:
/// ---
/// assert(doir_builder_create_block(null, invalidEntityHandle, invalidEntityHandle, null) == invalidEntityHandle);
/// ---
export extern(C) DoirEntity doir_builder_create_block(doir.core.capi.DoirContext* context, DoirEntity parent, DoirEntity insert_before, const(char)* name) @trusted {
	auto evaluation = evaluationOf(context);
	if (evaluation is null) return invalidEntityHandle;
	return cast(DoirEntity) doir.core.ir_builder.createBlock(*evaluation, cast(ecrs.registry.EntityId) parent, cast(ecrs.registry.EntityId) parent, cast(ecrs.registry.EntityId) insert_before, optionalSlice(name));
}

/// Creates a new `namespace` declaration inside `parent` before `insert_before` (`IR-Build`).
///
/// Params:
///   context = Active DOIR context.
///   parent = Enclosing block or namespace entity.
///   insert_before = Sibling entity to insert before, or `invalidEntityHandle` to append.
///   name = Optional NUL-terminated namespace name.
///
/// Returns: Newly created namespace entity, or `invalidEntityHandle` on failure.
///
/// Examples:
/// ---
/// assert(doir_builder_create_namespace(null, invalidEntityHandle, invalidEntityHandle, null) == invalidEntityHandle);
/// ---
export extern(C) DoirEntity doir_builder_create_namespace(doir.core.capi.DoirContext* context, DoirEntity parent, DoirEntity insert_before, const(char)* name) @trusted {
	auto evaluation = evaluationOf(context);
	if (evaluation is null) return invalidEntityHandle;
	return cast(DoirEntity) doir.core.ir_builder.createNamespace(*evaluation, cast(ecrs.registry.EntityId) parent, cast(ecrs.registry.EntityId) parent, cast(ecrs.registry.EntityId) insert_before, optionalSlice(name));
}

/// Creates a new aggregate `type` declaration inside `parent` before `insert_before` (`IR-Build`).
///
/// Params:
///   context = Active DOIR context.
///   parent = Enclosing block or namespace entity.
///   insert_before = Sibling entity to insert before, or `invalidEntityHandle` to append.
///   name = Optional NUL-terminated type name.
///
/// Returns: Newly created aggregate type entity, or `invalidEntityHandle` on failure.
///
/// Examples:
/// ---
/// assert(doir_builder_create_type(null, invalidEntityHandle, invalidEntityHandle, null) == invalidEntityHandle);
/// ---
export extern(C) DoirEntity doir_builder_create_type(doir.core.capi.DoirContext* context, DoirEntity parent, DoirEntity insert_before, const(char)* name) @trusted {
	auto evaluation = evaluationOf(context);
	if (evaluation is null) return invalidEntityHandle;
	return cast(DoirEntity) doir.core.ir_builder.createType(*evaluation, cast(ecrs.registry.EntityId) parent, cast(ecrs.registry.EntityId) parent, cast(ecrs.registry.EntityId) insert_before, optionalSlice(name));
}

/// Creates a new function-type declaration returning `return_type` inside `parent` before `insert_before` (`IR-Build`).
///
/// Params:
///   context = Active DOIR context.
///   parent = Enclosing block or namespace entity.
///   insert_before = Sibling entity to insert before, or `invalidEntityHandle` to append.
///   name = Optional NUL-terminated function type name.
///   return_type = Return type entity, or `invalidEntityHandle` for `void`.
///
/// Returns: Newly created function type entity, or `invalidEntityHandle` on failure.
///
/// Examples:
/// ---
/// assert(doir_builder_create_function_type(null, invalidEntityHandle, invalidEntityHandle, null, invalidEntityHandle) == invalidEntityHandle);
/// ---
export extern(C) DoirEntity doir_builder_create_function_type(doir.core.capi.DoirContext* context, DoirEntity parent, DoirEntity insert_before, const(char)* name, DoirEntity return_type) @trusted {
	auto evaluation = evaluationOf(context);
	if (evaluation is null) return invalidEntityHandle;
	return cast(DoirEntity) doir.core.ir_builder.createFunctionType(*evaluation, cast(ecrs.registry.EntityId) parent, cast(ecrs.registry.EntityId) parent, cast(ecrs.registry.EntityId) insert_before, optionalSlice(name), cast(ecrs.registry.EntityId) return_type);
}

/// Appends a parameter `(name: parameter_type)` onto `function_type` (`IR-Build`, `WF-Par`).
///
/// Params:
///   context = Active DOIR context.
///   function_type = Target function type entity.
///   name = Optional NUL-terminated parameter name.
///   parameter_type = Parameter type entity.
///
/// Returns: Newly created parameter entity, or `invalidEntityHandle` on failure.
///
/// Examples:
/// ---
/// assert(doir_builder_create_parameter(null, invalidEntityHandle, null, invalidEntityHandle) == invalidEntityHandle);
/// ---
export extern(C) DoirEntity doir_builder_create_parameter(doir.core.capi.DoirContext* context, DoirEntity function_type, const(char)* name, DoirEntity parameter_type) @trusted {
	auto evaluation = evaluationOf(context);
	if (evaluation is null) return invalidEntityHandle;
	return cast(DoirEntity) doir.core.ir_builder.createParameter(*evaluation, cast(ecrs.registry.EntityId) function_type, cast(ecrs.registry.EntityId) function_type, optionalSlice(name), cast(ecrs.registry.EntityId) parameter_type);
}

/// Creates a function declaration with body `Block` inside `parent` before `insert_before` (`IR-Build`).
///
/// Params:
///   context = Active DOIR context.
///   parent = Enclosing block or namespace entity.
///   insert_before = Sibling entity to insert before, or `invalidEntityHandle` to append.
///   name = Optional NUL-terminated function name.
///   function_type = Function type entity.
///
/// Returns: Newly created function entity, or `invalidEntityHandle` on failure.
///
/// Examples:
/// ---
/// assert(doir_builder_create_function(null, invalidEntityHandle, invalidEntityHandle, null, invalidEntityHandle) == invalidEntityHandle);
/// ---
export extern(C) DoirEntity doir_builder_create_function(doir.core.capi.DoirContext* context, DoirEntity parent, DoirEntity insert_before, const(char)* name, DoirEntity function_type) @trusted {
	auto evaluation = evaluationOf(context);
	if (evaluation is null) return invalidEntityHandle;
	return cast(DoirEntity) doir.core.ir_builder.createFunction(*evaluation, cast(ecrs.registry.EntityId) parent, cast(ecrs.registry.EntityId) parent, cast(ecrs.registry.EntityId) insert_before, optionalSlice(name), cast(ecrs.registry.EntityId) function_type);
}

/// Creates a valueless declaration (`name : declaration_type`) inside `parent` before `insert_before` (`IR-Build`).
///
/// Params:
///   context = Active DOIR context.
///   parent = Enclosing block, aggregate type, or namespace entity.
///   insert_before = Sibling entity to insert before, or `invalidEntityHandle` to append.
///   name = Optional NUL-terminated declaration name.
///   declaration_type = Declared type entity.
///
/// Returns: Newly created declaration entity, or `invalidEntityHandle` on failure.
///
/// Examples:
/// ---
/// assert(doir_builder_create_valueless(null, invalidEntityHandle, invalidEntityHandle, null, invalidEntityHandle) == invalidEntityHandle);
/// ---
export extern(C) DoirEntity doir_builder_create_valueless(doir.core.capi.DoirContext* context, DoirEntity parent, DoirEntity insert_before, const(char)* name, DoirEntity declaration_type) @trusted {
	auto evaluation = evaluationOf(context);
	if (evaluation is null) return invalidEntityHandle;
	return cast(DoirEntity) doir.core.ir_builder.createValueless(*evaluation, cast(ecrs.registry.EntityId) parent, cast(ecrs.registry.EntityId) parent, cast(ecrs.registry.EntityId) insert_before, optionalSlice(name), cast(ecrs.registry.EntityId) declaration_type);
}

/// Creates an alias declaration (`name : alias = target`) inside `parent` before `insert_before` (`IR-Build`).
///
/// Params:
///   context = Active DOIR context.
///   parent = Enclosing block or namespace entity.
///   insert_before = Sibling entity to insert before, or `invalidEntityHandle` to append.
///   name = Optional NUL-terminated alias name.
///   target = Target entity referenced by the alias.
///
/// Returns: Newly created alias entity, or `invalidEntityHandle` on failure.
///
/// Examples:
/// ---
/// assert(doir_builder_create_alias(null, invalidEntityHandle, invalidEntityHandle, null, invalidEntityHandle) == invalidEntityHandle);
/// ---
export extern(C) DoirEntity doir_builder_create_alias(doir.core.capi.DoirContext* context, DoirEntity parent, DoirEntity insert_before, const(char)* name, DoirEntity target) @trusted {
	auto evaluation = evaluationOf(context);
	if (evaluation is null) return invalidEntityHandle;
	return cast(DoirEntity) doir.core.ir_builder.createAlias(*evaluation, cast(ecrs.registry.EntityId) parent, cast(ecrs.registry.EntityId) parent, cast(ecrs.registry.EntityId) insert_before, optionalSlice(name), cast(ecrs.registry.EntityId) target);
}

/// Creates an integer constant declaration inside `block` before `insert_before` (`IR-Build`).
///
/// Params:
///   context = Active DOIR context.
///   block = Enclosing block entity.
///   insert_before = Sibling entity to insert before, or `invalidEntityHandle` to append.
///   type_entity = Integer type entity.
///   bits = Raw two's-complement bit pattern.
///
/// Returns: Newly created constant entity, or `invalidEntityHandle` on failure.
///
/// Examples:
/// ---
/// assert(doir_builder_create_integer_constant(null, invalidEntityHandle, invalidEntityHandle, invalidEntityHandle, 0) == invalidEntityHandle);
/// ---
export extern(C) DoirEntity doir_builder_create_integer_constant(doir.core.capi.DoirContext* context, DoirEntity block, DoirEntity insert_before, DoirEntity type_entity, ulong bits) @trusted {
	auto evaluation = evaluationOf(context);
	if (evaluation is null) return invalidEntityHandle;
	return cast(DoirEntity) doir.core.ir_builder.createIntegerConstant(*evaluation, cast(ecrs.registry.EntityId) block, cast(ecrs.registry.EntityId) block, cast(ecrs.registry.EntityId) insert_before, cast(ecrs.registry.EntityId) type_entity, bits);
}

/// Creates a floating-point constant declaration inside `block` before `insert_before` (`IR-Build`).
///
/// Params:
///   context = Active DOIR context.
///   block = Enclosing block entity.
///   insert_before = Sibling entity to insert before, or `invalidEntityHandle` to append.
///   type_entity = Float type entity.
///   bits = Raw IEEE-754 / bfloat bit pattern.
///
/// Returns: Newly created constant entity, or `invalidEntityHandle` on failure.
///
/// Examples:
/// ---
/// assert(doir_builder_create_float_constant(null, invalidEntityHandle, invalidEntityHandle, invalidEntityHandle, 0) == invalidEntityHandle);
/// ---
export extern(C) DoirEntity doir_builder_create_float_constant(doir.core.capi.DoirContext* context, DoirEntity block, DoirEntity insert_before, DoirEntity type_entity, ulong bits) @trusted {
	auto evaluation = evaluationOf(context);
	if (evaluation is null) return invalidEntityHandle;
	return cast(DoirEntity) doir.core.ir_builder.createFloatConstant(*evaluation, cast(ecrs.registry.EntityId) block, cast(ecrs.registry.EntityId) block, cast(ecrs.registry.EntityId) insert_before, cast(ecrs.registry.EntityId) type_entity, bits);
}

/// Creates a byte-string constant declaration inside `block` before `insert_before` (`IR-Build`).
///
/// Params:
///   context = Active DOIR context.
///   block = Enclosing block entity.
///   insert_before = Sibling entity to insert before, or `invalidEntityHandle` to append.
///   type_entity = Byte-pointer type entity.
///   data = UTF-8 / byte data pointer (may be null when `length == 0`).
///   length = Byte length of `data`.
///
/// Returns: Newly created byte constant entity, or `invalidEntityHandle` on failure.
///
/// Examples:
/// ---
/// assert(doir_builder_create_byte_constant(null, invalidEntityHandle, invalidEntityHandle, invalidEntityHandle, null, 0) == invalidEntityHandle);
/// ---
export extern(C) DoirEntity doir_builder_create_byte_constant(doir.core.capi.DoirContext* context, DoirEntity block, DoirEntity insert_before, DoirEntity type_entity, const(char)* data, size_t length) @trusted {
	auto evaluation = evaluationOf(context);
	if (evaluation is null) return invalidEntityHandle;
	const bytes = (data is null || length == 0) ? null : data[0 .. length];
	return cast(DoirEntity) doir.core.ir_builder.createByteConstant(*evaluation, cast(ecrs.registry.EntityId) block, cast(ecrs.registry.EntityId) block, cast(ecrs.registry.EntityId) insert_before, cast(ecrs.registry.EntityId) type_entity, bytes);
}

/// Creates a call statement inside `block` before `insert_before` (`IR-Build`).
///
/// Params:
///   context = Active DOIR context.
///   block = Enclosing block entity.
///   insert_before = Sibling entity to insert before, or `invalidEntityHandle` to append.
///   result_type = Call result type entity.
///   callee = Callee function or aggregate entity.
///
/// Returns: Newly created call entity, or `invalidEntityHandle` on failure.
///
/// Examples:
/// ---
/// assert(doir_builder_create_call(null, invalidEntityHandle, invalidEntityHandle, invalidEntityHandle, invalidEntityHandle) == invalidEntityHandle);
/// ---
export extern(C) DoirEntity doir_builder_create_call(doir.core.capi.DoirContext* context, DoirEntity block, DoirEntity insert_before, DoirEntity result_type, DoirEntity callee) @trusted {
	auto evaluation = evaluationOf(context);
	if (evaluation is null) return invalidEntityHandle;
	return cast(DoirEntity) doir.core.ir_builder.createCall(*evaluation, cast(ecrs.registry.EntityId) block, cast(ecrs.registry.EntityId) block, cast(ecrs.registry.EntityId) insert_before, cast(ecrs.registry.EntityId) result_type, cast(ecrs.registry.EntityId) callee);
}

/// Appends `argument` to `call`'s argument list (`IR-Build`).
///
/// Params:
///   context = Active DOIR context.
///   call = Target call entity.
///   argument = Argument entity to append.
///
/// Returns: `call` on success, or `invalidEntityHandle` on failure.
///
/// Examples:
/// ---
/// assert(doir_builder_append_argument(null, invalidEntityHandle, invalidEntityHandle) == invalidEntityHandle);
/// ---
export extern(C) DoirEntity doir_builder_append_argument(doir.core.capi.DoirContext* context, DoirEntity call, DoirEntity argument) @trusted {
	auto evaluation = evaluationOf(context);
	if (evaluation is null) return invalidEntityHandle;
	return cast(DoirEntity) doir.core.ir_builder.appendArgument(*evaluation, cast(ecrs.registry.EntityId) call, cast(ecrs.registry.EntityId) call, cast(ecrs.registry.EntityId) argument);
}


// --- inspection, cloning, and rewriting --------------------------------------

/// Returns the `index`-th statement inside `block`, or `invalidEntityHandle` if out of range (`IR-Build`).
///
/// Params:
///   context = Active DOIR context.
///   block = Block entity.
///   index = Zero-based statement index.
///
/// Returns: Statement entity, or `invalidEntityHandle`.
///
/// Examples:
/// ---
/// assert(doir_builder_statement_at(null, invalidEntityHandle, 0) == invalidEntityHandle);
/// ---
export extern(C) DoirEntity doir_builder_statement_at(const(doir.core.capi.DoirContext)* context, DoirEntity block, size_t index) @trusted {
	auto evaluation = evaluationOf(cast(doir.core.capi.DoirContext*) context);
	if (evaluation is null) return invalidEntityHandle;
	return cast(DoirEntity) doir.core.ir_builder.statementAt(*evaluation.store, cast(ecrs.registry.EntityId) block, index);
}

/// Returns the `index`-th argument of `call`, or `invalidEntityHandle` if out of range (`IR-Build`).
///
/// Params:
///   context = Active DOIR context.
///   call = Call entity.
///   index = Zero-based argument index.
///
/// Returns: Argument entity, or `invalidEntityHandle`.
///
/// Examples:
/// ---
/// assert(doir_builder_argument_at(null, invalidEntityHandle, 0) == invalidEntityHandle);
/// ---
export extern(C) DoirEntity doir_builder_argument_at(const(doir.core.capi.DoirContext)* context, DoirEntity call, size_t index) @trusted {
	auto evaluation = evaluationOf(cast(doir.core.capi.DoirContext*) context);
	if (evaluation is null) return invalidEntityHandle;
	return cast(DoirEntity) doir.core.ir_builder.argumentAt(*evaluation.store, cast(ecrs.registry.EntityId) call, index);
}

/// Returns the `index`-th parameter of `function_type`, or `invalidEntityHandle` if out of range (`IR-Build`).
///
/// Params:
///   context = Active DOIR context.
///   function_type = Function type entity.
///   index = Zero-based parameter index.
///
/// Returns: Parameter entity, or `invalidEntityHandle`.
///
/// Examples:
/// ---
/// assert(doir_builder_parameter_at(null, invalidEntityHandle, 0) == invalidEntityHandle);
/// ---
export extern(C) DoirEntity doir_builder_parameter_at(const(doir.core.capi.DoirContext)* context, DoirEntity function_type, size_t index) @trusted {
	auto evaluation = evaluationOf(cast(doir.core.capi.DoirContext*) context);
	if (evaluation is null) return invalidEntityHandle;
	return cast(DoirEntity) doir.core.ir_builder.parameterAt(*evaluation.store, cast(ecrs.registry.EntityId) function_type, index);
}

/// Deep-clones `source_block` into `target_parent` before `insert_before`, remapping internal references (`IR-Clone`).
///
/// Params:
///   context = Active DOIR context.
///   source_block = Block entity to clone.
///   target_parent = Destination parent block entity.
///   insert_before = Sibling entity to insert before, or `invalidEntityHandle` to append.
///
/// Returns: Newly cloned block entity, or `invalidEntityHandle` on failure.
///
/// Examples:
/// ---
/// assert(doir_builder_clone_block(null, invalidEntityHandle, invalidEntityHandle, invalidEntityHandle) == invalidEntityHandle);
/// ---
export extern(C) DoirEntity doir_builder_clone_block(doir.core.capi.DoirContext* context, DoirEntity source_block, DoirEntity target_parent, DoirEntity insert_before) @trusted {
	auto evaluation = evaluationOf(context);
	if (evaluation is null) return invalidEntityHandle;
	return cast(DoirEntity) doir.core.ir_builder.cloneBlock(*evaluation, cast(ecrs.registry.EntityId) target_parent, cast(ecrs.registry.EntityId) source_block, cast(ecrs.registry.EntityId) target_parent, cast(ecrs.registry.EntityId) insert_before);
}

/// Replaces `call`'s callee with `new_callee` (`IR-Build`).
///
/// Params:
///   context = Active DOIR context.
///   call = Target call entity.
///   new_callee = Replacement callee entity.
///
/// Returns: `call` on success, or `invalidEntityHandle` on failure.
///
/// Examples:
/// ---
/// assert(doir_builder_replace_callee(null, invalidEntityHandle, invalidEntityHandle) == invalidEntityHandle);
/// ---
export extern(C) DoirEntity doir_builder_replace_callee(doir.core.capi.DoirContext* context, DoirEntity call, DoirEntity new_callee) @trusted {
	auto evaluation = evaluationOf(context);
	if (evaluation is null) return invalidEntityHandle;
	return cast(DoirEntity) doir.core.ir_builder.replaceCallee(*evaluation, cast(ecrs.registry.EntityId) call, cast(ecrs.registry.EntityId) call, cast(ecrs.registry.EntityId) new_callee);
}

/// Replaces argument `index` of `call` with `new_argument` (`IR-Build`).
///
/// Params:
///   context = Active DOIR context.
///   call = Target call entity.
///   index = Zero-based argument index.
///   new_argument = Replacement argument entity.
///
/// Returns: `call` on success, or `invalidEntityHandle` on failure.
///
/// Examples:
/// ---
/// assert(doir_builder_replace_argument(null, invalidEntityHandle, 0, invalidEntityHandle) == invalidEntityHandle);
/// ---
export extern(C) DoirEntity doir_builder_replace_argument(doir.core.capi.DoirContext* context, DoirEntity call, size_t index, DoirEntity new_argument) @trusted {
	auto evaluation = evaluationOf(context);
	if (evaluation is null) return invalidEntityHandle;
	return cast(DoirEntity) doir.core.ir_builder.replaceArgument(*evaluation, cast(ecrs.registry.EntityId) call, cast(ecrs.registry.EntityId) call, index, cast(ecrs.registry.EntityId) new_argument);
}

/// Replaces all argument references to `old_entity` inside its enclosing level with `new_entity` (`IR-Build`).
///
/// Params:
///   context = Active DOIR context.
///   old_entity = Entity whose uses are rewritten.
///   new_entity = Replacement entity.
///
/// Returns: Number of uses replaced, or `0` on invalid context.
///
/// Examples:
/// ---
/// assert(doir_builder_replace_uses(null, invalidEntityHandle, invalidEntityHandle) == 0);
/// ---
export extern(C) size_t doir_builder_replace_uses(doir.core.capi.DoirContext* context, DoirEntity old_entity, DoirEntity new_entity) @trusted {
	auto evaluation = evaluationOf(context);
	if (evaluation is null) return 0;
	immutable replaced = doir.core.ir_builder.replaceUses(*evaluation, cast(ecrs.registry.EntityId) old_entity, cast(ecrs.registry.EntityId) old_entity, cast(ecrs.registry.EntityId) new_entity);
	return replaced == fp.pointer.notFound ? 0 : replaced;
}

/// Moves `statement` into `target_block` before `insert_before`, maintaining `Parent`, `Block`, and `LexicalPosition` atomically (`IR-Build`, `WF-Par`).
///
/// Params:
///   context = Active DOIR context.
///   statement = Statement entity to move.
///   target_block = Destination block entity.
///   insert_before = Sibling entity to insert before, or `invalidEntityHandle` to append.
///
/// Returns: True on success, false otherwise.
///
/// Examples:
/// ---
/// assert(!doir_builder_move_statement(null, invalidEntityHandle, invalidEntityHandle, invalidEntityHandle));
/// ---
export extern(C) bool doir_builder_move_statement(doir.core.capi.DoirContext* context, DoirEntity statement, DoirEntity target_block, DoirEntity insert_before) @trusted {
	auto evaluation = evaluationOf(context);
	if (evaluation is null) return false;
	return doir.core.ir_builder.moveStatement(*evaluation, cast(ecrs.registry.EntityId) target_block, cast(ecrs.registry.EntityId) statement, cast(ecrs.registry.EntityId) target_block, cast(ecrs.registry.EntityId) insert_before);
}

/// Removes `statement` from `block` (`IR-Build`, `WF-Par`).
///
/// Params:
///   context = Active DOIR context.
///   block = Enclosing block entity.
///   statement = Statement entity to remove.
///
/// Returns: True if removed, false otherwise.
///
/// Examples:
/// ---
/// assert(!doir_builder_remove_statement(null, invalidEntityHandle, invalidEntityHandle));
/// ---
export extern(C) bool doir_builder_remove_statement(doir.core.capi.DoirContext* context, DoirEntity block, DoirEntity statement) @trusted {
	auto evaluation = evaluationOf(context);
	if (evaluation is null) return false;
	return doir.core.ir_builder.removeStatement(*evaluation, cast(ecrs.registry.EntityId) block, cast(ecrs.registry.EntityId) block, cast(ecrs.registry.EntityId) statement);
}

/// Applies 64-bit `flag_bit` onto `target` (`IR-Build`, `M-Flag`).
///
/// Params:
///   context = Active DOIR context.
///   target = Target entity.
///   flag_bit = Flag bit mask to set.
///
/// Returns: `target` on success, or `invalidEntityHandle` on failure.
///
/// Examples:
/// ---
/// assert(doir_builder_apply_flag(null, invalidEntityHandle, 0) == invalidEntityHandle);
/// ---
export extern(C) DoirEntity doir_builder_apply_flag(doir.core.capi.DoirContext* context, DoirEntity target, ulong flag_bit) @trusted {
	auto evaluation = evaluationOf(context);
	if (evaluation is null) return invalidEntityHandle;
	return cast(DoirEntity) doir.core.ir_builder.applyFlag(*evaluation, cast(ecrs.registry.EntityId) target, cast(ecrs.registry.EntityId) target, flag_bit);
}

/// Attaches a synthetic source location `(file, byte_start, byte_end)` onto `target` (`IR-Build`, `AT-Source`).
///
/// Params:
///   context = Active DOIR context.
///   target = Target entity.
///   file = NUL-terminated file path string.
///   byte_start = Inclusive start byte offset.
///   byte_end = Exclusive end byte offset.
///
/// Returns: `target` on success, or `invalidEntityHandle` on failure.
///
/// Examples:
/// ---
/// assert(doir_builder_set_source_location(null, invalidEntityHandle, null, 0, 0) == invalidEntityHandle);
/// ---
export extern(C) DoirEntity doir_builder_set_source_location(doir.core.capi.DoirContext* context, DoirEntity target, const(char)* file, size_t byte_start, size_t byte_end) @trusted {
	auto evaluation = evaluationOf(context);
	if (evaluation is null) return invalidEntityHandle;
	return cast(DoirEntity) doir.core.ir_builder.setSourceLocation(*evaluation, cast(ecrs.registry.EntityId) target, cast(ecrs.registry.EntityId) target, optionalSlice(file), byte_start, byte_end);
}

/// Appends an out-of-band CFG successor `target_label` onto `statement` (`CFG-Edge`).
///
/// Params:
///   context = Active DOIR context.
///   statement = Statement or call entity.
///   target_label = Target label entity.
///
/// Returns: `statement` on success, or `invalidEntityHandle` on failure.
///
/// Examples:
/// ---
/// assert(doir_builder_add_extra_successor(null, invalidEntityHandle, invalidEntityHandle) == invalidEntityHandle);
/// ---
export extern(C) DoirEntity doir_builder_add_extra_successor(doir.core.capi.DoirContext* context, DoirEntity statement, DoirEntity target_label) @trusted {
	auto evaluation = evaluationOf(context);
	if (evaluation is null) return invalidEntityHandle;
	return cast(DoirEntity) doir.core.ir_builder.addExtraSuccessor(*evaluation, cast(ecrs.registry.EntityId) statement, cast(ecrs.registry.EntityId) statement, cast(ecrs.registry.EntityId) target_label);
}

/// Returns the `index`-th out-of-band CFG successor attached to `statement`, or `invalidEntityHandle` if out of range (`CFG-Edge`).
///
/// Params:
///   context = Active DOIR context.
///   statement = Statement or call entity.
///   index = Zero-based successor index.
///
/// Returns: Target label entity, or `invalidEntityHandle`.
///
/// Examples:
/// ---
/// assert(doir_builder_extra_successor_at(null, invalidEntityHandle, 0) == invalidEntityHandle);
/// ---
export extern(C) DoirEntity doir_builder_extra_successor_at(const(doir.core.capi.DoirContext)* context, DoirEntity statement, size_t index) @trusted {
	auto evaluation = evaluationOf(cast(doir.core.capi.DoirContext*) context);
	if (evaluation is null) return invalidEntityHandle;
	return cast(DoirEntity) doir.core.ir_builder.extraSuccessorAt(*evaluation.store, cast(ecrs.registry.EntityId) statement, index);
}

/// Returns the number of distinct live call entities referencing `target` as a callee or argument (`IR-Build`).
///
/// Params:
///   context = Active DOIR context.
///   target = Target entity handle.
///
/// Returns: Number of distinct call users of `target`, or `0` on invalid handle.
///
/// Examples:
/// ---
/// assert(doir_builder_use_count(null, invalidEntityHandle) == 0);
/// ---
export extern(C) size_t doir_builder_use_count(doir.core.capi.DoirContext* context, DoirEntity target) @trusted {
	auto evaluation = evaluationOf(context);
	if (evaluation is null) return 0;
	return doir.core.ir_builder.useCount(*evaluation, cast(ecrs.registry.EntityId) target);
}

/// Returns the `index`-th distinct live call entity referencing `target`, or `invalidEntityHandle` if out of range (`IR-Build`).
///
/// Params:
///   context = Active DOIR context.
///   target = Target entity handle.
///   index = Zero-based user index.
///
/// Returns: User call entity handle, or `invalidEntityHandle`.
///
/// Examples:
/// ---
/// assert(doir_builder_use_at(null, invalidEntityHandle, 0) == invalidEntityHandle);
/// ---
export extern(C) DoirEntity doir_builder_use_at(doir.core.capi.DoirContext* context, DoirEntity target, size_t index) @trusted {
	auto evaluation = evaluationOf(context);
	if (evaluation is null) return invalidEntityHandle;
	return cast(DoirEntity) doir.core.ir_builder.useAt(*evaluation, cast(ecrs.registry.EntityId) target, index);
}

/// Reports a Level-0 compiler diagnostic (`0=info`, `1=warning`, `2=error`) annotated on `target` (`DG-Report`, `S-Error`).
///
/// Params:
///   context = Active DOIR context.
///   severity = Severity code (`0=info`, `1=warning`, `2=error`).
///   message = NUL-terminated diagnostic headline.
///   help = Optional NUL-terminated hint text (may be null).
///   target = Annotated entity handle.
///
/// Returns: Annotated entity handle, or `invalidEntityHandle` on invalid context.
///
/// Examples:
/// ---
/// assert(doir_builder_report_diagnostic(null, 2, "err", null, invalidEntityHandle) == invalidEntityHandle);
/// ---
export extern(C) DoirEntity doir_builder_report_diagnostic(doir.core.capi.DoirContext* context, ubyte severity, const(char)* message, const(char)* help, DoirEntity target) @trusted {
	auto evaluation = evaluationOf(context);
	if (evaluation is null) return invalidEntityHandle;
	return cast(DoirEntity) doir.core.ir_builder.reportDiagnostic(*evaluation, cast(ecrs.registry.EntityId) target, severity, optionalSlice(message), optionalSlice(help), cast(ecrs.registry.EntityId) target);
}

/// Runs unified structural `IR-Invariants` verification over `scope_entity` (or all levels when `invalidEntityHandle`) (`IR-Invariants`, `T-Legal`).
///
/// Params:
///   context = Active DOIR context.
///   scope_entity = Root block or declaration handle, or `invalidEntityHandle`.
///
/// Returns: True when every checked invariant holds, false otherwise.
///
/// Examples:
/// ---
/// assert(!doir_builder_verify(null, invalidEntityHandle));
/// ---
export extern(C) bool doir_builder_verify(doir.core.capi.DoirContext* context, DoirEntity scope_entity) @trusted {
	auto evaluation = evaluationOf(context);
	if (evaluation is null) return false;
	return doir.core.ir_builder.verifyIr(*evaluation, cast(ecrs.registry.EntityId) scope_entity, cast(ecrs.registry.EntityId) scope_entity);
}


// --- helpers -----------------------------------------------------------------

private doir.core.evaluation.Evaluation* evaluationOf(doir.core.capi.DoirContext* context) @trusted {
	if (context is null || context.ops is null || context.ops.builderEvaluation is null) return null;
	return context.ops.builderEvaluation(context);
}

private const(char)[] optionalSlice(const(char)* text) @trusted {
	return text is null ? null : fp.string.slice(text);
}

private ecrs.registry.EntityId lookupPathInBlock(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId blockEntity, const(char)[] path) {
	auto store = evaluation.store;
	ecrs.registry.EntityId current = blockEntity;
	size_t cursor = 0;
	while (cursor < path.length) {
		size_t dot = cursor;
		while (dot < path.length && path[dot] != '.') ++dot;
		const segment = path[cursor .. dot];
		current = findChildNamed(*store, *evaluation.strings, current, segment);
		if (current == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
		current = doir.core.types.through(*store, current);
		cursor = dot < path.length ? dot + 1 : path.length;
	}
	return current;
}

private ecrs.registry.EntityId findChildNamed(ref const ecrs.context.Context store, ref const doir.core.strings.Strings strings, ecrs.registry.EntityId blockEntity, const(char)[] segment) {
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(store, blockEntity);
	if (block is null) return ecrs.registry.invalidEntity;
	foreach (entry; fp.dynarray.slice(block.related)) {
		const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(store, entry);
		if (named !is null && doir.core.strings.text(strings, named.value) == segment)
			return entry;
	}
	return ecrs.registry.invalidEntity;
}


// --- tests -------------------------------------------------------------------

@system unittest { // Level-0 compiler.attributes.*, compiler.field_of, compiler.handle_equal, compiler.retype_string, and compiler.builder.* in real DOIR comptime evaluation
	static import fp.io;
	const(char)* preludeDir = null;
	auto direct = fp.io.readFile("reference/compiler.doir");
	if (!direct.isNull) {
		fp.string.free(direct.get);
		preludeDir = ".";
	} else {
		auto parent = fp.io.readFile("../reference/compiler.doir");
		if (!parent.isNull) {
			fp.string.free(parent.get);
			preludeDir = "..";
		}
	}
	if (preludeDir is null) return;
	doir.core.capi.DoirOptions opts;
	doir.core.capi.doir_options_init(&opts);
	opts.prelude_dir = preludeDir;
	doir.core.capi.DoirContext* context = null;
	assert(doir.core.capi.doir_mizu_jit_create(&opts, &context) == doir.core.capi.DoirStatus.DOIR_OK, "creates Mizu JIT context");
	scope(exit) doir.core.capi.doir_context_destroy(context);

	static immutable string source =
		"my_tag : type = {\n"
		~ "\tweight : compiler.u64\n"
		~ "}\n"
		~ "sample : type = {\n"
		~ "\ta : std.numbers.u32\n"
		~ "\tb : std.numbers.u32\n"
		~ "}\n"
		~ "tag_entity : compiler.entity = compiler.entity_of(my_tag)\n"
		~ "tag_id : compiler.pointer_sized = compiler.attributes.id_of_type(tag_entity)\n"
		~ "sample_entity : compiler.entity = compiler.entity_of(sample)\n"
		~ "w99 : compiler.u64 = 99\n"
		~ "tag_val : my_tag = my_tag(w99)\n"
		~ "_ : my_tag = compiler.attributes.set(sample_entity, tag_id, tag_val)\n"
		~ "inspect : () -> std.numbers.u64 = {\n"
		~ "\tdef : compiler.attributes.core.type_definition = compiler.attributes.get(sample_entity, compiler.attributes.core.id_type_definition)\n"
		~ "\tsize_field : compiler.entity = compiler.entity_of(compiler.attributes.core.type_definition.size_bits)\n"
		~ "\tsize_bits : compiler.pointer_sized = compiler.field_of(def, size_field)\n"
		~ "\tgot_tag : my_tag = compiler.attributes.get(sample_entity, tag_id)\n"
		~ "\tweight_field : compiler.entity = compiler.entity_of(my_tag.weight)\n"
		~ "\tweight : compiler.u64 = compiler.field_of(got_tag, weight_field)\n"
		~ "\tmatched : compiler.pointer_sized = compiler.attributes.query_count(compiler.invalid_entity, tag_id)\n"
		~ "\tzero : compiler.pointer_sized = 0\n"
		~ "\tfirst : compiler.entity = compiler.attributes.query_at(compiler.invalid_entity, tag_id, zero)\n"
		~ "\tsame : compiler.bit = compiler.handle_equal(first, sample_entity)\n"
		~ "\tsame_u64 : compiler.u64 = std.numbers.widen(same)\n"
		~ "\ts1 : compiler.u64 = std.integer.add(size_bits, weight)\n"
		~ "\ts2 : compiler.u64 = std.integer.add(s1, matched)\n"
		~ "\ttotal : std.numbers.u64 = std.integer.add(s2, same_u64)\n"
		~ "\t_ : _ = std.return(total)\n"
		~ "}\n"
		~ "result : std.numbers.u64 = inspect()\n"
		~ "read_result : () -> std.numbers.u64 = {\n"
		~ "\tr : std.numbers.u64 = std.comptime_to_runtime(result)\n"
		~ "\t_ : _ = std.return(r)\n"
		~ "}\n";
	assert(doir.core.capi.doir_load_source(context, "level0_attr.doir", source.ptr, source.length) == doir.core.capi.DoirStatus.DOIR_OK, "loads Level-0 attributes DOIR program");
	doir.core.capi.DoirValue outVal;
	assert(doir.core.capi.doir_call(context, "read_result", null, 0, &outVal) == doir.core.capi.DoirStatus.DOIR_OK, "calls read_result");
	// size_bits (64) + weight (99) + matched (1) + same_u64 (1) == 165
	assert(outVal.as.u64 == 165, "Level-0 core attribute + user aggregate field_of + query_count + query_at + handle_equal == 165");
}
