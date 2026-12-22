/// The core's semantics: what a declaration means, worked out once, in lexical order (`roadmap.md` Phase 5, Principle 10).
/// `evaluate` is the entry point for one declaration; DOIR's queries call it and record its read log as their `Reads`.
/// The rules it applies, and the tags of the rules it decides in full, grow phase by phase; a question it cannot answer yet is left `pending`, neither accepted nor rejected.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.builders;
/// static import doir.core.evaluation;
/// static import doir.core.strings;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto root = doir.core.builders.createRoot(store);
/// immutable declaration = doir.core.builders.pushDeclaration(root, doir.core.strings.StringId(1));
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(evaluate(evaluation, declaration, null));
/// ---
module doir.core.semantics;

static import diagnose;
static import doir.core.bootstrap;
static import doir.core.components.ast;
static import doir.core.components.semantics;
static import doir.core.components.source;
static import doir.core.components.types;
static import doir.core.diagnostics;
static import doir.core.evaluation;
static import doir.core.folding;
static import doir.core.limits;
static import doir.core.modifiers;
static import doir.core.positions;
static import doir.core.profile;
static import doir.core.resolution;
static import doir.core.strings;
static import doir.core.types;
static import doir.core.typing;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;

@nogc nothrow:

/// The rule tags whose every case the core decides, for `tests/conformance.py --profile core`; a reject case for any other tag that the core passes is pending.
/// The parser decides `I-Language`, since no frontend is registered; resolution decides the rules of names, aliases and pastes.
static immutable string[] decidedTags = ["I-Language", "R-Unqual", "R-Qual", "R-Param", "R-Merge", "A-Res", "WF-Unique", "WF-Order", "WF-Term", "B-Tail", "B-Defer", "I-Paste", "I-Import", "I-Export", "I-ExportPath", "I-ExportNS", "M-Freeze", "Q-Cycle", "TF-Self", "V-Literal", "V-Move", "S-Assign", "S-Numeric", "TF-Construct", "D-Deduce", "D-Return", "D-Assert", "F-Default", "P-Core", "M-SymbolName", "TF-Overload", "FP-Address"];

/// Whether `evaluation.program`'s root block is required to end with a terminator (`L-Entry`, `WF-Term`).
enum EntryTerminator : ubyte {
	optional, /// Library, module, build-script, or embedded root: no root terminator required.
	required, /// Standalone program script root: must end with a terminator call.
}

// How to fix a `WF-Term` error for a block or program root.
private enum terminatorHint = "end it with a call that leaves it: `std.return` to return from a function, `std.block_result` to give the block its value, `std.halt`, or a tail call, as in `_ : _ = std.return(result)`";

// --- WF-Order, B-Tail, and WF-Term helpers -----------------------------------

// Finds the enclosing function body declaration for `declaration`, climbing only through `block` values, or `invalidEntity` if outside every function body.
private ecrs.registry.EntityId enclosingFunctionOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId declaration) {
	auto store = evaluation.store;
	immutable blockType = doir.core.resolution.builtinNamed(evaluation, "block");
	ecrs.registry.EntityId cursor = declaration;
	foreach (climb; 0 .. 2 * doir.core.limits.maxNesting + 2) {
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, cursor);
		if (parent is null) return ecrs.registry.invalidEntity;
		cursor = parent.parent;
		const typeComponent = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, cursor);
		if (typeComponent is null) return ecrs.registry.invalidEntity;
		immutable resolvedType = doir.core.types.through(*store, typeComponent.type);
		if (doir.core.types.shapeOf(*store, resolvedType) == doir.core.types.Shape.function_
			&& ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, cursor))
			return cursor;
		if (resolvedType != blockType) return ecrs.registry.invalidEntity;
	}
	return ecrs.registry.invalidEntity;
}

// Whether `type` is a generic type parameter of `functionType`.
private bool isParameterOfFunction(ref const ecrs.context.Context store, ecrs.registry.EntityId functionType, ecrs.registry.EntityId type) {
	const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(store, type);
	return parent !is null && parent.parent == functionType;
}

// Checks `B-Tail` placement rules: a tail call must sit inside a function body and be the last statement of its block.
private bool checkTailPlacement(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId declaration, doir.core.evaluation.ReadLog* log) {
	auto store = evaluation.store;
	const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*store, declaration);
	if (flags is null || (flags.flags & doir.core.components.ast.Flags.Tail) == 0) return true;
	if (!ecrs.context.hasComponent!(doir.core.components.ast.Call)(*store, declaration)) return true;
	immutable enclosing = enclosingFunctionOf(evaluation, declaration);
	if (enclosing == ecrs.registry.invalidEntity) {
		cast(void) doir.core.evaluation.report(evaluation, declaration, diagnose.Kind.error,
			"B-Tail: this tail call is outside every function body, so it has nothing to return from",
			"move it into a function body, or drop `tail` to make it a plain call");
		return false;
	}
	if (!doir.core.evaluation.read(evaluation, log, enclosing)) return false;
	const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, declaration);
	if (parent is null) return true;
	if (!doir.core.evaluation.read(evaluation, log, parent.parent)) return false;
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, parent.parent);
	if (block is null) return true;
	auto entries = fp.dynarray.slice(block.related);
	foreach (i, entry; entries) {
		if (entry != declaration) continue;
		if (i + 1 < entries.length) {
			immutable doir.core.diagnostics.Related[1] after = [doir.core.diagnostics.Related([entries[i + 1]], "this statement follows the tail call, so it never runs")];
			cast(void) doir.core.evaluation.report(evaluation, declaration, diagnose.Kind.error,
				"B-Tail: this tail call ends its block, but statements follow it",
				"make the tail call the block's last statement, or drop `tail` to make it a plain call", after[]);
			return false;
		}
		break;
	}
	return true;
}

// Checks `B-Tail` return-type equivalence between a typed tail call and its enclosing function.
private bool checkTailReturnType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId declaration, doir.core.evaluation.ReadLog* log) {
	auto store = evaluation.store;
	const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*store, declaration);
	if (flags is null || (flags.flags & doir.core.components.ast.Flags.Tail) == 0) return true;
	immutable enclosing = enclosingFunctionOf(evaluation, declaration);
	if (enclosing == ecrs.registry.invalidEntity) return true;
	if (!doir.core.evaluation.read(evaluation, log, enclosing)) return false;
	const enclosingDecl = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, enclosing);
	if (enclosingDecl is null) return true;
	immutable enclosingFunctionType = doir.core.types.demandThrough(evaluation, enclosingDecl.type);
	const enclosingReturnComp = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*store, enclosingFunctionType);
	immutable voidType = doir.core.resolution.builtinNamed(evaluation, "void");
	immutable expectedReturn = enclosingReturnComp is null ? voidType : doir.core.types.demandThrough(evaluation, enclosingReturnComp.type);
	if (expectedReturn == ecrs.registry.invalidEntity || isParameterOfFunction(*store, enclosingFunctionType, expectedReturn)) return true;
	const callTypeComp = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, declaration);
	ecrs.registry.EntityId actualReturn = callTypeComp is null ? voidType : doir.core.types.demandThrough(evaluation, callTypeComp.type);
	if (actualReturn == ecrs.registry.invalidEntity || isParameterOfFunction(*store, enclosingFunctionType, actualReturn)) return true;
	if (doir.core.types.equivalent(evaluation, expectedReturn, actualReturn)) return true;
	immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([enclosing], "the enclosing function's return type is declared here")];
	cast(void) doir.core.evaluation.report(evaluation, declaration, diagnose.Kind.error,
		"B-Tail: this tail call's return type does not match its enclosing function's return type",
		"match the callee's return type to the enclosing function, or drop `tail` to make it a plain call", related[]);
	return false;
}

// Checks `B-Defer`: a block registered with `std.defer(body)` must yield `std.nothing` (`void`).
private bool checkDeferBlock(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId declaration, doir.core.evaluation.ReadLog* log) {
	auto store = evaluation.store;
	const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, declaration);
	if (call is null) return true;
	immutable callee = doir.core.types.through(*store, call.callee);
	char[256] pathBuf;
	const deferPath = doir.core.folding.stdPath(evaluation, callee, pathBuf);
	if (deferPath != "defer" && deferPath != "defer_on_return") return true;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, declaration);
	if (inputs is null || fp.dynarray.size(inputs.related) != 1) return true;
	immutable deferredBlock = doir.core.types.demandThrough(evaluation, inputs.related[0]);
	if (deferredBlock == ecrs.registry.invalidEntity || !doir.core.evaluation.read(evaluation, log, deferredBlock)) return !evaluation.refused;
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, deferredBlock);
	if (block is null) return true;
	immutable voidType = doir.core.resolution.builtinNamed(evaluation, "void");
	foreach (statement; fp.dynarray.slice(block.related)) {
		if (!doir.core.evaluation.read(evaluation, log, statement)) return false;
		doir.core.types.demand(evaluation, statement);
		const stmtCall = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, statement);
		if (stmtCall is null) continue;
		immutable stmtCallee = doir.core.types.through(*store, stmtCall.callee);
		char[256] stmtStdBuf;
		char[128] stmtBuiltinBuf;
		immutable isResult = doir.core.folding.stdPath(evaluation, stmtCallee, stmtStdBuf) == "block_result"
			|| doir.core.profile.builtinPath(evaluation, stmtCallee, stmtBuiltinBuf) == "block_result";
		if (!isResult) continue;
		const stmtTypeComp = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, statement);
		if (stmtTypeComp is null) continue;
		immutable yielded = doir.core.types.demandThrough(evaluation, stmtTypeComp.type);
		if (yielded == ecrs.registry.invalidEntity || yielded == voidType) continue;
		immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([statement], "this deferred block yields a value here instead of `std.nothing`")];
		cast(void) doir.core.evaluation.report(evaluation, declaration, diagnose.Kind.error,
			"B-Defer: a deferred block must yield `std.nothing`",
			"end the deferred block with `_ : _ = std.block_result(std.nothing)`", related[]);
		return false;
	}
	return !evaluation.refused;
}

// Whether `first` appears strictly before `second` inside `parentBlock`.
private bool appearsStrictlyBefore(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId parentBlock, ecrs.registry.EntityId first, ecrs.registry.EntityId second) {
	auto store = evaluation.store;
	if (evaluation.positions !is null) {
		const firstPosition = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*store, first);
		const secondPosition = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*store, second);
		if (firstPosition !is null && secondPosition !is null && firstPosition.at != secondPosition.at)
			return doir.core.positions.precedes(*evaluation.positions, firstPosition.at, secondPosition.at);
	}
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, parentBlock);
	if (block is null) return false;
	foreach (entry; fp.dynarray.slice(block.related)) {
		if (entry == first) return true;
		if (entry == second) return false;
	}
	return false;
}

// Whether `entity` is a plain value declaration subject to `WF-Order` (not a type, namespace, function, label, parameter, field, or valueless prototype).
private bool isPlainValue(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity) {
	auto store = evaluation.store;
	const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*store, entity);
	if (flags !is null && (flags.flags & (doir.core.components.ast.Flags.Namespace | doir.core.components.ast.Flags.Valueless)) != 0) return false;
	if (ecrs.context.hasComponent!(doir.core.components.ast.LookupAlias)(*store, entity)) return false;
	if (doir.core.types.shapeOf(*store, entity) != doir.core.types.Shape.none) return false;
	const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, entity);
	if (parent !is null) {
		immutable parentShape = doir.core.types.shapeOf(*store, parent.parent);
		if (parentShape == doir.core.types.Shape.aggregate || parentShape == doir.core.types.Shape.function_) return false;
	}
	auto typeComponent = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, entity);
	if (typeComponent is null && doir.core.evaluation.stateOf(evaluation, entity, doir.core.evaluation.Question.value) == doir.core.evaluation.State.unasked) {
		doir.core.types.demand(evaluation, entity);
		typeComponent = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, entity);
	}
	if (typeComponent is null) return false;
	immutable valueType = doir.core.types.through(*store, typeComponent.type);
	if (valueType == ecrs.registry.invalidEntity) return false;
	if (doir.core.types.shapeOf(*store, valueType) == doir.core.types.Shape.function_) return false;
	if (doir.core.types.isExternDataDeclaration(*store, entity)) return false;
	if (valueType == doir.core.resolution.builtinNamed(evaluation, "type")
		|| valueType == doir.core.resolution.builtinNamed(evaluation, "namespace")
		|| valueType == doir.core.resolution.builtinNamed(evaluation, "alias")
		|| valueType == doir.core.resolution.builtinNamed(evaluation, "deduced_type")
		|| valueType == doir.core.resolution.compilerNamed(evaluation, "label"))
		return false;
	// Level-1 backend `std.place_label()` declarations may type labels as `compiler.entity` for `compiler.assembler.label_number`.
	if (valueType == doir.core.resolution.compilerNamed(evaluation, "entity")) {
		if (const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, entity)) {
			const calleeName = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, doir.core.types.through(*store, call.callee));
			if (calleeName !is null && evaluation.strings !is null && doir.core.strings.text(*evaluation.strings, calleeName.value) == "place_label")
				return false;
		}
	}
	return true;
}

// Finds the first statement in `parentBlock` passing `blockEntity` as an argument or value reference, or `invalidEntity` if unspliced.
private ecrs.registry.EntityId firstSpliceSite(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId parentBlock, ecrs.registry.EntityId blockEntity) {
	auto store = evaluation.store;
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, parentBlock);
	if (block is null) return ecrs.registry.invalidEntity;
	const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, blockEntity);
	immutable blockName = named is null ? doir.core.strings.unnamed : named.value;
	foreach (entry; fp.dynarray.slice(block.related)) {
		if (const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, entry)) {
			foreach (argument; fp.dynarray.slice(inputs.related))
				if (doir.core.types.through(*store, argument) == blockEntity) return entry;
		}
		if (blockName == doir.core.strings.unnamed) continue;
		if (const lookupInputs = ecrs.context.findComponent!(doir.core.components.ast.LookupFunctionInputs)(*store, entry)) {
			foreach (argumentName; fp.dynarray.slice(lookupInputs.names))
				if (argumentName == blockName) return entry;
		}
		if (const lookupValue = ecrs.context.findComponent!(doir.core.components.ast.LookupValue)(*store, entry))
			if (lookupValue.name == blockName) return entry;
	}
	return ecrs.registry.invalidEntity;
}

// Whether `site` is inside an ordered block (not a type definition or function type signature).
private bool inOrderedBlock(ref const ecrs.context.Context store, ecrs.registry.EntityId parentBlock) {
	immutable shape = doir.core.types.shapeOf(store, parentBlock);
	return shape != doir.core.types.Shape.aggregate && shape != doir.core.types.Shape.function_;
}

private enum OrderBoundary : ubyte { sameBlock, namespace_, splicedBlock }

private bool reportValueOrder(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId declaration, ecrs.registry.EntityId resolved, OrderBoundary boundary) {
	const nameComponent = ecrs.context.findComponent!(doir.core.components.ast.Name)(*evaluation.store, resolved);
	const spelled = (nameComponent is null || evaluation.strings is null) ? "this value" : doir.core.strings.text(*evaluation.strings, nameComponent.value);
	string noteText = "it gets its value here, after it is used";
	string messageSuffix = "' is used before the declaration that gives it a value";
	string hintPrefix = "a block runs from top to bottom, so move the declaration of '";
	string hintSuffix = "' above this statement";
	if (boundary == OrderBoundary.namespace_) {
		noteText = "it gets its value here, after the namespace";
		messageSuffix = "' is used in a namespace before the enclosing block gives it a value";
		hintPrefix = "a namespace binds in source order, so move the declaration of '";
		hintSuffix = "' above the namespace";
	} else if (boundary == OrderBoundary.splicedBlock) {
		noteText = "it gets its value here, after the block runs";
		messageSuffix = "' is used in a block that runs before the enclosing block gives it a value";
		hintPrefix = "a spliced block runs where it is called, so move the declaration of '";
		hintSuffix = "' above the statement that runs the block";
	}
	fp.string.String message, hint;
	scope(exit) {
		fp.string.free(message);
		fp.string.free(hint);
	}
	if (!fp.string.append(message, "WF-Order: '", spelled, messageSuffix) || !fp.string.append(hint, hintPrefix, spelled, hintSuffix)) {
		evaluation.refused = true;
		return false;
	}
	const doir.core.diagnostics.Related[1] bound = [doir.core.diagnostics.Related([resolved], noteText)];
	cast(void) doir.core.evaluation.report(evaluation, declaration, diagnose.Kind.error, fp.string.slice(message), fp.string.slice(hint), bound[]);
	return false;
}

// Checks `WF-Order` for `declaration` reading `target`: plain values cannot be read before their binding in lexical execution order.
private bool checkValueOrder(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId declaration, ecrs.registry.EntityId target, doir.core.evaluation.ReadLog* log) {
	if (target == ecrs.registry.invalidEntity) return true;
	auto store = evaluation.store;
	immutable resolved = doir.core.types.through(*store, target);
	if (resolved == ecrs.registry.invalidEntity || resolved == declaration) return true;
	const targetParent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, resolved);
	if (targetParent is null || !inOrderedBlock(*store, targetParent.parent)) return true;
	immutable blockType = doir.core.resolution.builtinNamed(evaluation, "block");
	ecrs.registry.EntityId effectiveSite = declaration;
	OrderBoundary boundary = OrderBoundary.sameBlock;
	foreach (climb; 0 .. 2 * doir.core.limits.maxNesting + 2) {
		const siteParent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, effectiveSite);
		if (siteParent is null || !inOrderedBlock(*store, siteParent.parent)) return true;
		if (siteParent.parent == targetParent.parent) {
			if (!appearsStrictlyBefore(evaluation, targetParent.parent, effectiveSite, resolved)) return true;
			if (!isPlainValue(evaluation, resolved)) return true;
			if (!doir.core.evaluation.read(evaluation, log, targetParent.parent)) return false;
			return reportValueOrder(evaluation, declaration, resolved, boundary);
		}
		immutable enclosing = siteParent.parent;
		const enclosingFlags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*store, enclosing);
		if (enclosingFlags !is null && (enclosingFlags.flags & doir.core.components.ast.Flags.Namespace) != 0) {
			effectiveSite = enclosing;
			boundary = OrderBoundary.namespace_;
			continue;
		}
		const enclosingType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, enclosing);
		if (enclosingType !is null && doir.core.types.through(*store, enclosingType.type) == blockType) {
			const outerParent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, enclosing);
			if (outerParent is null) return true;
			immutable splice = firstSpliceSite(evaluation, outerParent.parent, enclosing);
			if (splice == ecrs.registry.invalidEntity) return true;
			effectiveSite = splice;
			boundary = OrderBoundary.splicedBlock;
			continue;
		}
		return true;
	}
	return true;
}

// Whether `callee` is `compiler.entity_of` or `std.meta.entity_of` (inspects entity handles, not runtime values).
private bool isEntityOfCall(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId callee) {
	if (evaluation.strings is null) return false;
	auto store = evaluation.store;
	immutable target = doir.core.types.through(*store, callee);
	const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, target);
	if (named is null || doir.core.strings.text(*evaluation.strings, named.value) != "entity_of") return false;
	const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, target);
	if (parent is null) return false;
	const parentNamed = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, parent.parent);
	if (parentNamed is null) return false;
	const parentText = doir.core.strings.text(*evaluation.strings, parentNamed.value);
	return parentText == "compiler" || parentText == "meta";
}

// Checks `WF-Order` on a call's callee and arguments.
private bool checkCallOrder(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId declaration, doir.core.evaluation.ReadLog* log) {
	auto store = evaluation.store;
	const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, declaration);
	if (call is null) return true;
	if (!checkValueOrder(evaluation, declaration, call.callee, log)) return false;
	if (isEntityOfCall(evaluation, call.callee)) return true;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, declaration);
	if (inputs is null) return true;
	foreach (argument; fp.dynarray.slice(inputs.related))
		if (!checkValueOrder(evaluation, declaration, argument, log)) return false;
	return true;
}

// Whether `statement` is a call carrying `Flags.Tail` or calling a function type carrying `Flags.Terminator` (`WF-Term`).
private bool isTerminatorStatement(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, doir.core.evaluation.ReadLog* log) {
	auto store = evaluation.store;
	if (!doir.core.evaluation.read(evaluation, log, statement)) return false;
	const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, statement);
	if (call is null) return false;
	const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*store, statement);
	if (flags !is null && (flags.flags & doir.core.components.ast.Flags.Tail) != 0) return true;
	immutable callee = doir.core.types.through(*store, call.callee);
	if (callee == ecrs.registry.invalidEntity || !doir.core.evaluation.read(evaluation, log, callee)) return false;
	doir.core.types.demand(evaluation, callee);
	const calleeTypeComp = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, callee);
	if (calleeTypeComp is null) return false;
	ecrs.registry.EntityId functionType = doir.core.types.demandThrough(evaluation, calleeTypeComp.type);
	if (functionType == ecrs.registry.invalidEntity) return false;
	if (const pointer = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*store, functionType)) {
		if (pointer.kind == doir.core.components.types.PointerKind.functionPointer)
			functionType = doir.core.types.demandThrough(evaluation, pointer.pointee);
	}
	if (functionType == ecrs.registry.invalidEntity || !doir.core.evaluation.read(evaluation, log, functionType)) return false;
	return (doir.core.types.flagsAt(evaluation, functionType, doir.core.positions.end) & doir.core.components.ast.Flags.Terminator) != 0;
}

// Whether `statement` is a call producing `compiler.label` (`std.place_label()`, `WF-Term`, `B-Label`).
private bool isLabelPlacement(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement) {
	auto store = evaluation.store;
	if (!ecrs.context.hasComponent!(doir.core.components.ast.Call)(*store, statement)) return false;
	immutable labelType = doir.core.resolution.compilerNamed(evaluation, "label");
	if (labelType == ecrs.registry.invalidEntity) return false;
	const typeComponent = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, statement);
	return typeComponent !is null && doir.core.types.through(*store, typeComponent.type) == labelType;
}

private enum BlockKind : ubyte { exempt, block, programRoot }

private bool hasBuildScriptCall(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId block) {
	const entries = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, block);
	if (entries is null) return false;
	foreach (statement; fp.dynarray.slice(entries.related)) {
		const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*evaluation.store, statement);
		if (call is null) continue;
		immutable callee = doir.core.types.through(*evaluation.store, call.callee);
		char[128] buffer;
		if (fp.string.startsWith(doir.core.profile.builtinPath(evaluation, callee, buffer), "build."))
			return true;
	}
	return false;
}

// Classifies `block` for `WF-Term`: executable function/`block` body, required program entry root, or exempt.
private BlockKind terminationKind(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId block) {
	auto store = evaluation.store;
	if (doir.core.evaluation.levelOf(evaluation, block) != fp.pointer.notFound) {
		if (!evaluation.requireEntryTerminator || block != evaluation.program || hasBuildScriptCall(evaluation, block))
			return BlockKind.exempt;
		return BlockKind.programRoot;
	}
	const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*store, block);
	if (flags !is null && (flags.flags & doir.core.components.ast.Flags.Namespace) != 0) return BlockKind.exempt;
	if (doir.core.types.shapeOf(*store, block) == doir.core.types.Shape.aggregate) return BlockKind.exempt;
	const typeComponent = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, block);
	if (typeComponent is null) return BlockKind.exempt;
	immutable resolvedType = doir.core.types.through(*store, typeComponent.type);
	immutable executable = resolvedType == doir.core.resolution.builtinNamed(evaluation, "block")
		|| doir.core.types.shapeOf(*store, resolvedType) == doir.core.types.Shape.function_;
	return executable ? BlockKind.block : BlockKind.exempt;
}

/// Validates semantic termination of `block` (`WF-Term`, `L-Entry`): executable blocks end with a `Flags.Terminator` or `Flags.Tail` call and contain no unreachable statements after a terminator other than `compiler.label` placements.
/// Returns false if `block` fails `WF-Term` (reported) or on allocation refusal (`evaluation.refused`).
///
/// Params:
///   evaluation = The evaluation state.
///   block = The block entity to validate.
///   log = Optional read log for incremental dependency tracking, or null.
///
/// Returns: True if `block` satisfies `WF-Term` (or is exempt), false if ill-formed or refused.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(checkBlockTermination(evaluation, ecrs.context.addEntity(store), null));
/// ---
bool checkBlockTermination(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId block, doir.core.evaluation.ReadLog* log) {
	if (!evaluation.checkTerminators) return true;
	if (!doir.core.evaluation.read(evaluation, log, block)) return false;
	immutable kind = terminationKind(evaluation, block);
	if (kind == BlockKind.exempt) return true;
	immutable isProgramRoot = kind == BlockKind.programRoot;
	auto store = evaluation.store;
	const blockComponent = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, block);
	const entries = blockComponent is null ? null : fp.dynarray.slice(blockComponent.related);
	if (entries.length == 0) {
		const message = isProgramRoot
			? "WF-Term: the program's last statement does not say where control goes next (L-Entry)"
			: "WF-Term: the block's last statement does not say where control goes next";
		cast(void) doir.core.evaluation.report(evaluation, block, diagnose.Kind.error, message, terminatorHint);
		return false;
	}
	bool valid = true;
	foreach (i, statement; entries[0 .. $ - 1]) {
		if (!isTerminatorStatement(evaluation, statement, log)) continue;
		const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*store, statement);
		if (flags !is null && (flags.flags & doir.core.components.ast.Flags.Tail) != 0) continue; // B-Tail reports this directly
		if (isLabelPlacement(evaluation, entries[i + 1])) continue;
		immutable doir.core.diagnostics.Related[1] after = [doir.core.diagnostics.Related([entries[i + 1]], "this statement follows the terminator and is not a label placement")];
		cast(void) doir.core.evaluation.report(evaluation, statement, diagnose.Kind.error,
			"WF-Term: unreachable statement follows a terminator in this block",
			"remove unreachable statements after the terminator, or place a label with `std.place_label()` to open a new basic block", after[]);
		valid = false;
	}
	immutable lastStatement = entries[$ - 1];
	if (isTerminatorStatement(evaluation, lastStatement, log))
		return checkBlockMoves(evaluation, block) && valid && !evaluation.refused;
	// Avoid cascading WF-Term when the last statement already failed resolution or is a poisoned error placeholder.
	if (ecrs.context.hasComponent!(doir.core.components.ast.LookupCall)(*store, lastStatement)
		&& !ecrs.context.hasComponent!(doir.core.components.ast.Call)(*store, lastStatement))
		return valid && !evaluation.refused;
	if (const lastType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, lastStatement))
		if (doir.core.types.isErrorType(*store, lastType.type)) return valid && !evaluation.refused;
	immutable subject = isProgramRoot ? lastStatement : block;
	const message = isProgramRoot
		? "WF-Term: the program's last statement does not say where control goes next (L-Entry)"
		: "WF-Term: the block's last statement does not say where control goes next";
	cast(void) doir.core.evaluation.report(evaluation, subject, diagnose.Kind.error, message, terminatorHint);
	return false;
}

private struct MovedBinding {
	ecrs.registry.EntityId target = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId moveSite = ecrs.registry.invalidEntity;
}

private const(char)[] callStdPath(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, ref char[256] buffer) {
	const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*evaluation.store, statement);
	if (call is null) return null;
	return doir.core.folding.stdPath(evaluation, doir.core.types.through(*evaluation.store, call.callee), buffer);
}

// bounded: `2 * doir.core.limits.maxNesting`, checked on entry
private bool hasMoveCallInTree(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId block, size_t depth) {
	if (depth >= 2 * doir.core.limits.maxNesting) return false;
	auto store = evaluation.store;
	const blockComp = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, block);
	if (blockComp is null) return false;
	immutable blockType = doir.core.resolution.builtinNamed(evaluation, "block");
	foreach (entry; fp.dynarray.slice(blockComp.related)) {
		char[256] buffer;
		const stmtPath = callStdPath(evaluation, entry, buffer);
		if (stmtPath == "move" || stmtPath == "copy") return true;
		const typeComp = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, entry);
		if (typeComp !is null && doir.core.types.through(*store, typeComp.type) == blockType
			&& ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, entry)) {
			if (hasMoveCallInTree(evaluation, entry, depth + 1)) return true;
		}
	}
	return false;
}

private const(MovedBinding)* findMovedBinding(const(MovedBinding)[] moved, ecrs.registry.EntityId target) {
	foreach (ref item; moved)
		if (item.target == target) return &item;
	return null;
}

private bool addMovedBinding(ref fp.dynarray.DynamicArray!MovedBinding moved, ecrs.registry.EntityId target, ecrs.registry.EntityId moveSite) {
	if (findMovedBinding(fp.dynarray.slice(moved), target) !is null) return true;
	return fp.dynarray.pushBack(moved, MovedBinding(target, moveSite));
}

private bool unionMovedBindings(ref fp.dynarray.DynamicArray!MovedBinding destination, const(MovedBinding)[] source) {
	foreach (ref item; source)
		if (!addMovedBinding(destination, item.target, item.moveSite)) return false;
	return true;
}

private bool checkOperandNotMoved(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, ecrs.registry.EntityId operand, const(MovedBinding)[] moved) {
	immutable resolved = doir.core.types.through(*evaluation.store, operand);
	const prior = findMovedBinding(moved, resolved);
	if (prior is null) return true;
	const doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([prior.moveSite], "value was moved here")];
	cast(void) doir.core.evaluation.report(evaluation, statement, diagnose.Kind.error,
		"V-Move: value was already moved by an earlier `std.move`",
		"use `std.copy` if the original binding is still needed on a reachable path", related[]);
	return false;
}

private void removeMovedBinding(ref fp.dynarray.DynamicArray!MovedBinding moved, ecrs.registry.EntityId target) {
	size_t writeIndex = 0;
	foreach (readIndex; 0 .. fp.dynarray.size(moved))
		if (moved[readIndex].target != target) moved[writeIndex++] = moved[readIndex];
	cast(void) fp.dynarray.resize(moved, writeIndex);
}

private ecrs.registry.EntityId loadedStackSlotOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId valueEntity) {
	auto store = evaluation.store;
	immutable target = doir.core.types.through(*store, valueEntity);
	char[256] buffer;
	if (callStdPath(evaluation, target, buffer) != "pointers.load") return ecrs.registry.invalidEntity;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, target);
	if (inputs is null || fp.dynarray.size(inputs.related) != 1) return ecrs.registry.invalidEntity;
	immutable slot = doir.core.types.through(*store, inputs.related[0]);
	if (callStdPath(evaluation, slot, buffer) != "stack.allocate") return ecrs.registry.invalidEntity;
	return slot;
}

private bool checkNotCopyMoveOnly(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, ecrs.registry.EntityId operand) {
	auto store = evaluation.store;
	immutable resolved = doir.core.types.through(*store, operand);
	const typeComp = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, resolved);
	if (typeComp is null) return true;
	immutable operandType = doir.core.types.through(*store, typeComp.type);
	immutable flags = doir.core.types.flagsAt(evaluation, operandType, doir.core.positions.end);
	if ((flags & doir.core.components.ast.Flags.MoveOnly) == 0) return true;
	cast(void) doir.core.evaluation.report(evaluation, statement, diagnose.Kind.error,
		"V-Move: cannot copy a `std.types.move_only` value",
		"transfer ownership with `std.move` instead of `std.copy`");
	return false;
}

private bool checkStatementOperandsNotMoved(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, const(MovedBinding)[] moved) {
	auto store = evaluation.store;
	const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, statement);
	if (call !is null) {
		if (!checkOperandNotMoved(evaluation, statement, call.callee, moved)) return false;
		if (isEntityOfCall(evaluation, call.callee)) return true;
		if (const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement))
			foreach (argument; fp.dynarray.slice(inputs.related))
				if (!checkOperandNotMoved(evaluation, statement, argument, moved)) return false;
	}
	return true;
}

private bool isDescendantOfBlock(ref const ecrs.context.Context store, ecrs.registry.EntityId entity, ecrs.registry.EntityId ancestor) {
	ecrs.registry.EntityId cursor = entity;
	foreach (climb; 0 .. 2 * doir.core.limits.maxNesting + 2) {
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(store, cursor);
		if (parent is null) return false;
		if (parent.parent == ancestor) return true;
		cursor = parent.parent;
	}
	return false;
}

private void removeMovesInside(ref const ecrs.context.Context store, ref fp.dynarray.DynamicArray!MovedBinding moved, ecrs.registry.EntityId ancestor) {
	size_t writeIndex = 0;
	foreach (readIndex; 0 .. fp.dynarray.size(moved)) {
		if (!isDescendantOfBlock(store, moved[readIndex].target, ancestor))
			moved[writeIndex++] = moved[readIndex];
	}
	cast(void) fp.dynarray.resize(moved, writeIndex);
}

private bool isFlowExitPath(const(char)[] path) {
	return path == "return" || path == "halt" || path == "unreachable" || path == "jump_to" || path == "jump_table";
}

private bool recordSimpleStatementMove(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entry, const(char)[] path, const(ecrs.registry.EntityId)[] arguments, ref fp.dynarray.DynamicArray!MovedBinding moved) {
	auto store = evaluation.store;
	if (path == "pointers.store" && arguments.length == 2) {
		if (!checkOperandNotMoved(evaluation, entry, arguments[1], fp.dynarray.slice(moved))) return false;
		removeMovedBinding(moved, doir.core.types.through(*store, arguments[0]));
		return true;
	}
	if (!checkStatementOperandsNotMoved(evaluation, entry, fp.dynarray.slice(moved))) return false;
	if (path == "copy" && arguments.length == 1)
		return checkNotCopyMoveOnly(evaluation, entry, arguments[0]);
	if (path == "move" && arguments.length == 1) {
		immutable movedTarget = doir.core.types.through(*store, arguments[0]);
		if (!addMovedBinding(moved, movedTarget, entry)) {
			evaluation.refused = true;
			return false;
		}
		immutable loadedSlot = loadedStackSlotOf(evaluation, movedTarget);
		if (loadedSlot != ecrs.registry.invalidEntity && !addMovedBinding(moved, loadedSlot, entry)) {
			evaluation.refused = true;
			return false;
		}
	}
	return true;
}

// bounded: `2 * doir.core.limits.maxNesting`, checked on entry
private bool checkBlockMovesRec(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId block, ref fp.dynarray.DynamicArray!MovedBinding moved, ref bool terminated, size_t depth) {
	if (depth >= 2 * doir.core.limits.maxNesting) return true;
	auto store = evaluation.store;
	const blockComp = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, block);
	if (blockComp is null) return true;
	immutable blockType = doir.core.resolution.builtinNamed(evaluation, "block");
	foreach (entry; fp.dynarray.slice(blockComp.related)) {
		const typeComp = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, entry);
		if (typeComp !is null && doir.core.types.through(*store, typeComp.type) == blockType
			&& ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, entry))
			continue;
		char[256] buffer;
		const path = callStdPath(evaluation, entry, buffer);
		if (path == "place_label") {
			terminated = false;
			continue;
		}
		if (terminated) continue;
		const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, entry);
		const arguments = inputs !is null ? fp.dynarray.slice(inputs.related) : null;
		if (path == "if" && arguments.length == 3) {
			if (!checkIfMoves(evaluation, entry, arguments, moved, terminated, depth)) return false;
			continue;
		}
		if ((path == "while" || path == "collect_while") && arguments.length == 2) {
			if (!checkLoopMoves(evaluation, ecrs.registry.invalidEntity, arguments[0], ecrs.registry.invalidEntity, arguments[1], moved, depth)) return false;
			continue;
		}
		if ((path == "for" || path == "collect_for") && arguments.length == 4) {
			if (!checkLoopMoves(evaluation, arguments[0], arguments[1], arguments[2], arguments[3], moved, depth)) return false;
			continue;
		}
		if (path == "run_block" && arguments.length == 1) {
			if (!checkBlockMovesRec(evaluation, doir.core.types.through(*store, arguments[0]), moved, terminated, depth + 1)) return false;
			continue;
		}
		if (!recordSimpleStatementMove(evaluation, entry, path, arguments, moved)) return false;
		const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*store, entry);
		if (isFlowExitPath(path) || (flags !is null && (flags.flags & doir.core.components.ast.Flags.Tail) != 0))
			terminated = true;
	}
	return true;
}

// bounded: `2 * doir.core.limits.maxNesting`, through `checkBlockMovesRec`
private bool checkIfMoves(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, const(ecrs.registry.EntityId)[] arguments, ref fp.dynarray.DynamicArray!MovedBinding moved, ref bool terminated, size_t depth) {
	if (!checkOperandNotMoved(evaluation, statement, arguments[0], fp.dynarray.slice(moved))) return false;
	auto store = evaluation.store;
	fp.dynarray.DynamicArray!MovedBinding thenMoved, elseMoved;
	scope(exit) {
		fp.dynarray.free(thenMoved);
		fp.dynarray.free(elseMoved);
	}
	if (!unionMovedBindings(thenMoved, fp.dynarray.slice(moved)) || !unionMovedBindings(elseMoved, fp.dynarray.slice(moved))) {
		evaluation.refused = true;
		return false;
	}
	bool thenTerm, elseTerm;
	thenTerm = false;
	elseTerm = false;
	if (!checkBlockMovesRec(evaluation, doir.core.types.through(*store, arguments[1]), thenMoved, thenTerm, depth + 1)) return false;
	if (!checkBlockMovesRec(evaluation, doir.core.types.through(*store, arguments[2]), elseMoved, elseTerm, depth + 1)) return false;
	cast(void) fp.dynarray.resize(moved, 0);
	if (!thenTerm && !unionMovedBindings(moved, fp.dynarray.slice(thenMoved))) { evaluation.refused = true; return false; }
	if (!elseTerm && !unionMovedBindings(moved, fp.dynarray.slice(elseMoved))) { evaluation.refused = true; return false; }
	if (thenTerm && elseTerm) terminated = true;
	return true;
}

// bounded: `2 * doir.core.limits.maxNesting`, through `checkBlockMovesRec`
private bool checkLoopMoves(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId initArg, ecrs.registry.EntityId condArg, ecrs.registry.EntityId stepArg, ecrs.registry.EntityId bodyArg, ref fp.dynarray.DynamicArray!MovedBinding moved, size_t depth) {
	auto store = evaluation.store;
	if (initArg != ecrs.registry.invalidEntity) {
		bool initTerm;
		initTerm = false;
		if (!checkBlockMovesRec(evaluation, doir.core.types.through(*store, initArg), moved, initTerm, depth + 1)) return false;
	}
	immutable condBlock = doir.core.types.through(*store, condArg);
	immutable bodyBlock = doir.core.types.through(*store, bodyArg);
	immutable stepBlock = stepArg != ecrs.registry.invalidEntity ? doir.core.types.through(*store, stepArg) : ecrs.registry.invalidEntity;
	foreach (pass; 0 .. 2) {
		if (pass > 0) {
			removeMovesInside(*store, moved, condBlock);
			removeMovesInside(*store, moved, bodyBlock);
			if (stepBlock != ecrs.registry.invalidEntity) removeMovesInside(*store, moved, stepBlock);
		}
		bool condTerm, bodyTerm;
		condTerm = false;
		bodyTerm = false;
		if (!checkBlockMovesRec(evaluation, condBlock, moved, condTerm, depth + 1)) return false;
		if (!checkBlockMovesRec(evaluation, bodyBlock, moved, bodyTerm, depth + 1)) return false;
		if (stepBlock != ecrs.registry.invalidEntity && !bodyTerm) {
			bool stepTerm;
			stepTerm = false;
			if (!checkBlockMovesRec(evaluation, stepBlock, moved, stepTerm, depth + 1)) return false;
		}
	}
	return true;
}

private bool checkBlockMoves(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId block) {
	auto store = evaluation.store;
	immutable isRoot = block == evaluation.program;
	const typeComp = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, block);
	immutable isFunc = typeComp !is null && doir.core.types.shapeOf(*store, doir.core.types.through(*store, typeComp.type)) == doir.core.types.Shape.function_;
	if (!isRoot && !isFunc) return true;
	if (!hasMoveCallInTree(evaluation, block, 0)) return true;
	fp.dynarray.DynamicArray!MovedBinding moved;
	scope(exit) fp.dynarray.free(moved);
	bool terminated;
	terminated = false;
	return checkBlockMovesRec(evaluation, block, moved, terminated, 0);
}

private bool blockCheckWaterfallHook(void*, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId block) {
	cast(void) checkBlockTermination(evaluation, block, null);
	return !evaluation.refused;
}

/// Installs the waterfall `WF-Term` block-termination hook on `evaluation` and configures whether `program`'s root must end with a terminator (`L-Entry`).
///
/// Params:
///   evaluation = The evaluation state.
///   entry = Whether `evaluation.program`'s root requires a terminator.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// enableTerminatorChecks(evaluation, EntryTerminator.required);
/// assert(evaluation.checkTerminators);
/// assert(evaluation.requireEntryTerminator);
/// ---
void enableTerminatorChecks(ref doir.core.evaluation.Evaluation evaluation, EntryTerminator entry = EntryTerminator.optional) {
	evaluation.checkTerminators = true;
	evaluation.requireEntryTerminator = entry == EntryTerminator.required;
	evaluation.demand.checkBlock = &blockCheckWaterfallHook;
}

// Whether `declaration` needs no further evaluation beyond resolution and typing (namespace, type, alias, prototype, field, parameter, or constructed pointer).
private bool decidedByResolution(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId declaration) {
	auto store = evaluation.store;
	immutable flags = doir.core.types.flagsAt(evaluation, declaration, doir.core.positions.end);
	if ((flags & doir.core.components.ast.Flags.Namespace) != 0 || ecrs.context.hasComponent!(doir.core.components.ast.LookupAlias)(*store, declaration)) return true;
	immutable shape = doir.core.types.shapeOf(*store, declaration);
	// A pointer the core constructed (M-Ctor) is a type with no value to evaluate, as an aggregate or function type is.
	if (shape == doir.core.types.Shape.aggregate || shape == doir.core.types.Shape.function_ || shape == doir.core.types.Shape.pointer) return !ecrs.context.hasComponent!(doir.core.components.ast.Call)(*store, declaration);
	// A block's or function's value is itself; its lines are evaluated where it is spliced or per call (B-Inline, C-FnType).
	auto declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, declaration);
	if (declared !is null && ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, declaration)) {
		immutable type = doir.core.types.through(*store, declared.type);
		if (type == doir.core.resolution.builtinNamed(evaluation, "block") || doir.core.types.shapeOf(*store, type) == doir.core.types.Shape.function_) return true;
	}
	if ((flags & doir.core.components.ast.Flags.Valueless) == 0) return false;
	// Valueless declarations are extern prototypes/globals (`I-Extern`), struct fields, or function parameters.
	auto type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, declaration);
	auto parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, declaration);
	immutable enclosing = parent is null ? doir.core.types.Shape.none : doir.core.types.shapeOf(*store, parent.parent);
	return (type !is null && doir.core.types.shapeOf(*store, type.type) == doir.core.types.Shape.function_)
		|| doir.core.types.isExternDataDeclaration(*store, declaration)
		|| enclosing == doir.core.types.Shape.aggregate || enclosing == doir.core.types.Shape.function_;
}

private enum ValueRefStatus : ubyte { notReference, done, failed }

// Evaluates a value-copy declaration `x : T = y` (`LookupValue`), propagating `Comptime` or `Runtime` and checking `S-Assign`.
private ValueRefStatus evaluateLookupValue(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId declaration, doir.core.evaluation.ReadLog* log) {
	auto store = evaluation.store;
	const refVal = ecrs.context.findComponent!(doir.core.components.ast.LookupValue)(*store, declaration);
	if (refVal is null) return ValueRefStatus.notReference;
	if (doir.core.folding.isPerCall(evaluation, declaration)) return ValueRefStatus.done;
	immutable targetFound = doir.core.resolution.lookup(evaluation, declaration, refVal.name, log);
	if (targetFound.outcome == doir.core.resolution.Outcome.failed) return ValueRefStatus.failed;
	if (targetFound.outcome != doir.core.resolution.Outcome.found) {
		doir.core.evaluation.pending(evaluation, declaration, "this value reference names something not yet resolved");
		return ValueRefStatus.done;
	}
	immutable target = doir.core.types.demandThrough(evaluation, targetFound.entity);
	if (!checkValueOrder(evaluation, declaration, target, log)) return ValueRefStatus.failed;
	const destDecl = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, declaration);
	const targetDecl = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, target);
	ecrs.registry.EntityId destType = destDecl is null ? ecrs.registry.invalidEntity : doir.core.types.demandThrough(evaluation, destDecl.type);
	immutable targetType = targetDecl is null ? ecrs.registry.invalidEntity : doir.core.types.demandThrough(evaluation, targetDecl.type);
	if (destType == ecrs.registry.invalidEntity && targetType != ecrs.registry.invalidEntity) {
		const written = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(*store, declaration);
		if (written !is null && evaluation.strings !is null && doir.core.strings.text(*evaluation.strings, written.name) == "_") {
			if (!ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(*store, declaration, doir.core.components.ast.TypeOf([targetType]))
				|| !doir.core.evaluation.wroteWhen!(doir.core.components.ast.TypeOf, doir.core.components.ast.LookupTypeOf)(evaluation, declaration)) {
				evaluation.refused = true;
				return ValueRefStatus.failed;
			}
			destType = targetType;
		}
	} else if (destType != ecrs.registry.invalidEntity && targetType != ecrs.registry.invalidEntity
		&& !doir.core.types.equivalent(evaluation, destType, targetType)) {
		cast(void) doir.core.evaluation.report(evaluation, declaration, diagnose.Kind.error, "S-Assign: this binding's value does not match its declared type", "declare the binding with a matching type or convert the value explicitly");
		return ValueRefStatus.failed;
	}
	const folded = doir.core.folding.valueOf(evaluation, target);
	if (!folded.isNull) {
		doir.core.components.semantics.Comptime copied = folded.get;
		if ((copied.kind == doir.core.components.semantics.ComptimeKind.integer || copied.kind == doir.core.components.semantics.ComptimeKind.float_)
			&& destType != ecrs.registry.invalidEntity)
			copied = doir.core.components.semantics.Comptime([destType], copied.bits, copied.kind);
		if (!ecrs.context.setComponent!(doir.core.components.semantics.Comptime)(*store, declaration, copied)
			|| !doir.core.evaluation.wrote!(doir.core.components.semantics.Comptime)(evaluation, declaration)) {
			evaluation.refused = true;
			return ValueRefStatus.failed;
		}
		return ValueRefStatus.done;
	}
	if (evaluation.program != ecrs.registry.invalidEntity && ecrs.context.hasComponent!(doir.core.components.semantics.Runtime)(*store, target)) {
		if (!ecrs.context.setComponent(*store, declaration, doir.core.components.semantics.Runtime.init)
			|| !doir.core.evaluation.wrote!(doir.core.components.semantics.Runtime)(evaluation, declaration)) {
			evaluation.refused = true;
			return ValueRefStatus.failed;
		}
		return ValueRefStatus.done;
	}
	doir.core.evaluation.pending(evaluation, declaration, "the core resolves this value reference but does not yet know its value");
	return ValueRefStatus.done;
}

private bool foldTypedCall(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId declaration) {
	final switch (doir.core.folding.fold(evaluation, declaration)) {
		case doir.core.folding.Folding.folded: return true;
		case doir.core.folding.Folding.failed: return false;
		case doir.core.folding.Folding.notACall, doir.core.folding.Folding.pending:
			if (doir.core.folding.isPerCall(evaluation, declaration)) return true;
			if (doir.core.folding.isRuntimeCall(evaluation, declaration)) {
				if (ecrs.context.setComponent(*evaluation.store, declaration, doir.core.components.semantics.Runtime.init) && doir.core.evaluation.wrote!(doir.core.components.semantics.Runtime)(evaluation, declaration)) return true;
				evaluation.refused = true;
				return false;
			}
			doir.core.evaluation.pending(evaluation, declaration, "the call is typed, but running it needs a comptime host or code generation");
			return true;
	}
}

private enum CallOutcome : ubyte {
	done,
	failed,
	notACall,
}

/// Validates call-specific semantic constraints (`B-Tail`, `WF-Order`, `B-Defer`) on an already typed call declaration.
///
/// Params:
///   evaluation = The evaluation state.
///   declaration = Typed call declaration entity id.
///   log = Optional read log for dependency tracking, or null.
///
/// Returns: True when every check holds, or false on violation or allocation refusal.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(checkCallSemantics(evaluation, ecrs.context.addEntity(store), null));
/// ---
bool checkCallSemantics(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId declaration, doir.core.evaluation.ReadLog* log) {
	return checkTailPlacement(evaluation, declaration, log)
		&& checkCallOrder(evaluation, declaration, log)
		&& checkTailReturnType(evaluation, declaration, log)
		&& checkDeferBlock(evaluation, declaration, log);
}

private CallOutcome evaluateCallDeclaration(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId declaration, doir.core.evaluation.ReadLog* log) {
	if (!checkTailPlacement(evaluation, declaration, log)) return CallOutcome.failed;
	final switch (doir.core.typing.typeCall(evaluation, declaration, log)) {
		case doir.core.typing.Typed.typed:
			if (!checkCallOrder(evaluation, declaration, log)) return CallOutcome.failed;
			if (!checkTailReturnType(evaluation, declaration, log)) return CallOutcome.failed;
			if (!checkDeferBlock(evaluation, declaration, log)) return CallOutcome.failed;
			return foldTypedCall(evaluation, declaration) ? CallOutcome.done : CallOutcome.failed;
		case doir.core.typing.Typed.failed: return CallOutcome.failed;
		case doir.core.typing.Typed.perSpecialization:
			if (!checkCallOrder(evaluation, declaration, log)) return CallOutcome.failed;
			if (!doir.core.folding.isPerCall(evaluation, declaration)) doir.core.evaluation.pending(evaluation, declaration, "this call is typed per specialization of its enclosing function");
			return CallOutcome.done;
		case doir.core.typing.Typed.pending:
			if (!checkCallOrder(evaluation, declaration, log)) return CallOutcome.failed;
			doir.core.evaluation.pending(evaluation, declaration, "the core cannot type this call yet");
			return CallOutcome.done;
		case doir.core.typing.Typed.notACall: return CallOutcome.notACall;
	}
}

// What a declaration means; false if that cannot be worked out, reported.
private bool evaluateDeclaration(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId declaration, doir.core.evaluation.ReadLog* log) {
	if (!doir.core.resolution.resolveDeclaration(evaluation, declaration, log) || !doir.core.bootstrap.reserveBuiltinType(evaluation, declaration)) return false;
	if (!doir.core.profile.allowed(evaluation, declaration)) return false;
	final switch (doir.core.bootstrap.fold(evaluation, declaration, log)) {
		case doir.core.bootstrap.Folded.folded: return true;
		case doir.core.bootstrap.Folded.failed: return false;
		case doir.core.bootstrap.Folded.pending:
			doir.core.evaluation.pending(evaluation, declaration, "an argument of this bootstrap call is not a constant the core folds yet");
			return true;
		case doir.core.bootstrap.Folded.notBootstrap: break;
	}
	final switch (doir.core.typing.typeLiteral(evaluation, declaration)) {
		case doir.core.typing.Typed.typed: return true;
		case doir.core.typing.Typed.failed: return false;
		case doir.core.typing.Typed.perSpecialization:
			if (!doir.core.folding.isPerCall(evaluation, declaration)) doir.core.evaluation.pending(evaluation, declaration, "this literal's type is a parameter of its function, typed per specialization");
			return true;
		case doir.core.typing.Typed.pending:
			doir.core.evaluation.pending(evaluation, declaration, "the type of this literal is not resolved yet");
			return true;
		case doir.core.typing.Typed.notACall: break;
	}
	final switch (evaluateCallDeclaration(evaluation, declaration, log)) {
		case CallOutcome.done: return true;
		case CallOutcome.failed: return false;
		case CallOutcome.notACall: break;
	}
	final switch (evaluateLookupValue(evaluation, declaration, log)) {
		case ValueRefStatus.done: return true;
		case ValueRefStatus.failed: return false;
		case ValueRefStatus.notReference: break;
	}
	const rawFlags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*evaluation.store, declaration);
	immutable bool isValueless = rawFlags !is null && (rawFlags.flags & doir.core.components.ast.Flags.Valueless) != 0;
	if (isValueless) {
		if (const valuelessType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, declaration)) {
			immutable resolvedType = doir.core.types.demandThrough(evaluation, valuelessType.type);
			if (doir.core.types.isErrorType(*evaluation.store, resolvedType)) {
				evaluation.poisoned = true;
				return true;
			}
		}
	}
	if (doir.core.types.isExternDataDeclaration(*evaluation.store, declaration)) {
		immutable extPtr = doir.core.components.semantics.Comptime([declaration], 0, doir.core.components.semantics.ComptimeKind.staticPointer);
		if (!ecrs.context.setComponent!(doir.core.components.semantics.Comptime)(*evaluation.store, declaration, extPtr)
			|| !doir.core.evaluation.wrote!(doir.core.components.semantics.Comptime)(evaluation, declaration)) {
			evaluation.refused = true;
			return false;
		}
		return true;
	}
	if (!decidedByResolution(evaluation, declaration)) {
		if (isValueless && evaluation.program != ecrs.registry.invalidEntity
			&& doir.core.modifiers.rootOf(*evaluation.store, declaration) == evaluation.program) {
			cast(void) doir.core.evaluation.report(evaluation, declaration, diagnose.Kind.error, "I-Extern: valueless declaration outside a type or function signature must be a function prototype or root/namespace pointer", "give this declaration an initializer, or declare an external pointer at file or namespace scope");
			return false;
		}
		doir.core.evaluation.pending(evaluation, declaration, "the core resolves this declaration but does not yet evaluate its value");
	}
	return true;
}

/// Works out what `declaration` means, once: an answered declaration is answered at once, and one that failed fails again without a second report.
/// The entities it reads go into `log` unless it is null.
/// Returns false if it has no meaning, reported in `evaluation.diagnostics`, or if an allocation was refused, which sets `evaluation.refused`.
///
/// Params:
///   evaluation = The evaluation state.
///   declaration = The declaration entity id.
///   log = Optional read log for dependency tracking, or null.
///
/// Returns: True on success, or false on failure or allocation refusal.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// doir.core.evaluation.ReadLog log;
/// scope(exit) doir.core.evaluation.free(log);
/// immutable entity = ecrs.context.addEntity(store);
/// assert(evaluate(evaluation, entity, &log));
/// assert(log.entities[0] == entity);
/// ---
bool evaluate(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId declaration, doir.core.evaluation.ReadLog* log) {
	final switch (doir.core.evaluation.begin(evaluation, declaration, doir.core.evaluation.Question.value)) {
		case doir.core.evaluation.Begun.answered: return true;
		case doir.core.evaluation.Begun.failed: return false;
		case doir.core.evaluation.Begun.started: break;
	}
	immutable answered = doir.core.evaluation.read(evaluation, log, declaration) && evaluateDeclaration(evaluation, declaration, log);
	if (!answered && !evaluation.refused)
		poisonFailedDeclaration(evaluation, declaration);
	doir.core.evaluation.end(evaluation, declaration, doir.core.evaluation.Question.value, answered ? doir.core.evaluation.Answer.answered : doir.core.evaluation.Answer.failed);
	// A type's layout is asked once it is answered, so one containing itself is a Q-Cycle of layouts, not of values (S-Field).
	if (answered && doir.core.types.shapeOf(*evaluation.store, declaration) == doir.core.types.Shape.aggregate) return !doir.core.types.layoutOf(evaluation, declaration).isNull;
	return answered;
}

private void poisonFailedDeclaration(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId declaration) {
	auto store = evaluation.store;
	if (ecrs.context.hasComponent!(doir.core.components.ast.TypeOf)(*store, declaration)) return;
	immutable levelCount = fp.dynarray.size(evaluation.levels);
	if (levelCount == 0) return;
	if (doir.core.modifiers.rootOf(*store, declaration) == evaluation.levels[levelCount - 1]) return;
	immutable errorType = doir.core.types.errorTypeOf(evaluation);
	if (errorType == ecrs.registry.invalidEntity || errorType == declaration) return;
	if (ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(*store, declaration, doir.core.components.ast.TypeOf([errorType]))
		&& doir.core.evaluation.wroteWhen!(doir.core.components.ast.TypeOf, doir.core.components.ast.LookupTypeOf)(evaluation, declaration)) {
		evaluation.poisoned = true;
	}
}

@system unittest {
	static import doir.core.parse;
	static import doir.core.strings;
	static import fp.dynarray;
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	doir.core.positions.Positions positions;
	scope(exit) doir.core.positions.free(positions);
	immutable root = doir.core.parse.parse(store, strings, positions, "w : u64 = 8\nu8 : type = compiler.base_type(w, w)\nx : u8 = 42\n").get.root;
	immutable builtin = doir.core.parse.parse(store, strings, positions, "type : type = {}\nu64 : type\ncompiler : namespace = {\n\tbase_type : (s: u64, a: u64) -> type\n}\n").get.root;
	immutable u64Entity = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, builtin).related[1];
	*ecrs.context.addComponent!(doir.core.components.ast.TypeDefinition)(store, u64Entity) = doir.core.components.ast.TypeDefinition(64, 64);
	auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
	scope(exit) doir.core.evaluation.free(evaluation);
	assert(doir.core.evaluation.addLevel(evaluation, root), "program level adds");
	assert(doir.core.evaluation.addLevel(evaluation, builtin), "builtin level adds");
	assert(doir.core.evaluation.evaluateFile!((ref state, declaration) => evaluate(state, declaration, null))(evaluation, builtin), "builtin level evaluates");
	assert(doir.core.evaluation.evaluateFile!((ref state, declaration) => evaluate(state, declaration, null))(evaluation, root), "program level evaluates");
	assert(fp.dynarray.size(evaluation.diagnostics) == 0, "valid program produces no diagnostics");
}

@system unittest { // a pointer type the core constructs, and a parameter typing a call demands, are answered rather than left pending (M-Ctor, TF-FnType)
	static import doir.core.parse;
	static import doir.core.strings;
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	doir.core.positions.Positions positions;
	scope(exit) doir.core.positions.free(positions);
	immutable root = doir.core.parse.parse(store, strings, positions, "p : type = compiler.pointer(word)\n").get.root;
	immutable builtin = doir.core.parse.parse(store, strings, positions, "type : type = {}\nword : type = {}\ncompiler : namespace = {\n\tpointer : (T: type) -> type\n\tkeep : (kept: type) -> type\n}\n").get.root;
	auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
	scope(exit) doir.core.evaluation.free(evaluation);
	assert(doir.core.evaluation.addLevel(evaluation, root), "program level adds");
	assert(doir.core.evaluation.addLevel(evaluation, builtin), "builtin level adds");
	assert(doir.core.evaluation.evaluateFile!((ref state, declaration) => evaluate(state, declaration, null))(evaluation, builtin), "builtin level evaluates");
	evaluation.pendingAt = ecrs.registry.invalidEntity;
	assert(doir.core.evaluation.evaluateFile!((ref state, declaration) => evaluate(state, declaration, null))(evaluation, root), "program level evaluates");
	immutable pointer = doir.core.types.through(store, ecrs.context.getComponent!(doir.core.components.ast.Block)(store, root).related[0]);
	assert(doir.core.types.shapeOf(store, pointer) == doir.core.types.Shape.pointer, "p aliases the constructed pointer");
	assert(evaluate(evaluation, pointer, null), "the pointer evaluates");
	assert(evaluation.pendingAt == ecrs.registry.invalidEntity, "and nothing is pending");

	auto compiler = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, builtin).related[2];
	immutable keep = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, compiler).related[1];
	immutable keepType = doir.core.types.through(store, ecrs.context.getComponent!(doir.core.components.ast.TypeOf)(store, keep).type);
	immutable kept = ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(store, keepType).related[0];
	assert(evaluate(evaluation, kept, null), "the parameter evaluates");
	assert(evaluation.pendingAt == ecrs.registry.invalidEntity, "a parameter is answered, as a field is");
}

@system unittest { // a program line calling a never-comptime function, or passing a runtime value, is runtime code, not pending; elsewhere it stays pending (C-Call, L-Entry)
	static import doir.core.components.semantics;
	static import doir.core.parse;
	static import doir.core.strings;
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	doir.core.positions.Positions positions;
	scope(exit) doir.core.positions.free(positions);
	immutable root = doir.core.parse.parse(store, strings, positions, "w : u64 = 8\nu8 : type = compiler.base_type(w, w)\nf_t : type = (v: u8) -> u8\n_ : type = compiler.never_comptime(f_t)\nf : f_t\nk : (v: u8) -> u8\n"
		~ "x : u8 = 1\ny : u8 = f(x)\nz : u8 = k(y)\nc : u8 = k(x)\n").get.root;
	immutable builtin = doir.core.parse.parse(store, strings, positions, "type : type = {}\nu64 : type\ncompiler : namespace = {\n\tbase_type : (s: u64, a: u64) -> type\n\tnever_comptime : (T: type) -> type\n}\n").get.root;
	immutable u64Entity = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, builtin).related[1];
	*ecrs.context.addComponent!(doir.core.components.ast.TypeDefinition)(store, u64Entity) = doir.core.components.ast.TypeDefinition(64, 64);
	auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
	scope(exit) doir.core.evaluation.free(evaluation);
	evaluation.program = root;
	assert(doir.core.evaluation.addLevel(evaluation, root), "program level adds");
	assert(doir.core.evaluation.addLevel(evaluation, builtin), "builtin level adds");
	assert(doir.core.evaluation.evaluateFile!((ref state, declaration) => evaluate(state, declaration, null))(evaluation, builtin), "builtin level evaluates");
	evaluation.pendingAt = ecrs.registry.invalidEntity;
	assert(doir.core.evaluation.evaluateFile!((ref state, declaration) => evaluate(state, declaration, null))(evaluation, root), "program level evaluates");
	auto lines = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, root).related;
	assert(ecrs.context.hasComponent!(doir.core.components.semantics.Runtime)(store, lines[7]), "a never-comptime callee runs as code");
	assert(ecrs.context.hasComponent!(doir.core.components.semantics.Runtime)(store, lines[8]), "so does a call passing its runtime value");
	assert(!ecrs.context.hasComponent!(doir.core.components.semantics.Runtime)(store, lines[9]), "a bodyless call of constants is not code");
	assert(evaluation.pendingAt == lines[9], "it waits for a comptime host");
}

@system unittest { // semantic WF-Term (Flags.Terminator + unreachable statements + place_label), B-Tail (placement + return type), and WF-Order (same block, namespace, spliced block)
	static import doir.core.parse;
	enum stubBuiltin = "type : type = {}\nvoid : type = {}\nblock : type = {}\nnamespace : type = {}\nalias : type = {}\ndeduced_type : type = {}\nu64 : type\n"
		~ "compiler : namespace = {\n"
		~ "\tlabel : type = {}\n"
		~ "\tbase_type : (s: u64, a: u64) -> type\n"
		~ "\tmark_terminator : (T: type) -> type\n"
		~ "\treturn_t : type = (T: deduced type, v: T) -> T\n"
		~ "\t_ : type = mark_terminator(return_t)\n"
		~ "\treturn : return_t\n"
		~ "\tblock_result : return_t\n"
		~ "\tjump_t : type = (target: label) -> void\n"
		~ "\t_ : type = mark_terminator(jump_t)\n"
		~ "\tjump_to : jump_t\n"
		~ "\tplace_label : () -> label\n"
		~ "\tnothing : void\n"
		~ "\tcopy : (T: type, v: T) -> T\n"
		~ "\tif : (c: u64, a: block, b: block) -> void\n"
		~ "}\n";
	bool runCase(const(char)[] source, const(char)[] expectedTag, EntryTerminator entry = EntryTerminator.optional) {
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		doir.core.strings.Strings strings;
		scope(exit) doir.core.strings.free(strings);
		doir.core.positions.Positions positions;
		scope(exit) doir.core.positions.free(positions);
		immutable root = doir.core.parse.parse(store, strings, positions, source).get.root;
		immutable builtin = doir.core.parse.parse(store, strings, positions, stubBuiltin).get.root;
		immutable u64Entity = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, builtin).related[6];
		*ecrs.context.addComponent!(doir.core.components.ast.TypeDefinition)(store, u64Entity) = doir.core.components.ast.TypeDefinition(64, 64);
		auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
		scope(exit) doir.core.evaluation.free(evaluation);
		if (entry == EntryTerminator.required) evaluation.program = root;
		assert(doir.core.evaluation.addLevel(evaluation, root), "root level adds");
		assert(doir.core.evaluation.addLevel(evaluation, builtin), "builtin level adds");
		assert(doir.core.evaluation.evaluateFile!((ref state, declaration) => evaluate(state, declaration, null))(evaluation, builtin), "builtin evaluates");
		enableTerminatorChecks(evaluation, entry);
		assert(doir.core.evaluation.evaluateFile!((ref state, declaration) => evaluate(state, declaration, null))(evaluation, root), "root evaluates");
		if (expectedTag is null) return fp.dynarray.size(evaluation.diagnostics) == 0;
		foreach (ref diagnostic; fp.dynarray.slice(evaluation.diagnostics))
			if (fp.string.startsWith(fp.string.slice(diagnostic.message), expectedTag)) return true;
		return false;
	}
	assert(runCase("f : () -> void = {\n\tx : u64 = 1\n}\n", "WF-Term:"), "missing body terminator fails WF-Term");
	assert(runCase("x : u64 = 1\n", "WF-Term:", EntryTerminator.required), "missing program root terminator fails WF-Term");
	assert(runCase("panic_t : type = () -> void\n_ : type = compiler.mark_terminator(panic_t)\npanic : panic_t\nf : () -> void = {\n\t_ : void = panic()\n}\n", null), "custom mark_terminator satisfies WF-Term");
	assert(runCase("f : () -> void = {\n\t_ : _ = compiler.return(compiler.nothing)\n\tx : u64 = 1\n}\n", "WF-Term:"), "unreachable statement after terminator fails WF-Term");
	assert(runCase("f : () -> void = {\n\t_ : void = compiler.jump_to(after)\n\tafter : compiler.label = compiler.place_label()\n\t_ : _ = compiler.return(compiler.nothing)\n}\n", null), "place_label immediately after jump_to satisfies WF-Term and WF-Order");
	assert(runCase("g : (v: u64) -> u64 = {\n\t_ : _ = compiler.return(v)\n}\nx : u64 = 1\n_ : _ = tail g(x)\n", "B-Tail:"), "tail call at root fails B-Tail");
	assert(runCase("g : (v: u64) -> u64 = {\n\t_ : _ = compiler.return(v)\n}\nf : (v: u64) -> u64 = {\n\tr : u64 = tail g(v)\n\t_ : _ = compiler.return(r)\n}\n", "B-Tail:"), "statement after tail call fails B-Tail");
	assert(runCase("w : u64 = 8\nu8 : type = compiler.base_type(w, w)\ng : (v: u8) -> u64 = {\n\tx : u64 = 1\n\t_ : _ = compiler.return(x)\n}\nf : (v: u8) -> u8 = {\n\t_ : _ = tail g(v)\n}\n", "B-Tail:"), "tail call with mismatched return type fails B-Tail");
	assert(runCase("y : u64 = compiler.copy(u64, v)\nv : u64 = 5\n", "WF-Order:"), "value read before binding fails WF-Order");
	assert(runCase("ns : namespace = {\n\ty : u64 = v\n}\nv : u64 = 5\n", "WF-Order:"), "value read in namespace before outer binding fails WF-Order");
	assert(runCase("c : u64 = 1\nblk : block = {\n\ty : u64 = compiler.copy(u64, late)\n\t_ : _ = compiler.block_result(compiler.nothing)\n}\n_ : void = compiler.if(c, blk, blk)\nlate : u64 = 5\n", "WF-Order:"), "spliced block reading value bound after splice fails WF-Order");
	assert(runCase("c : u64 = 1\nblk : block = {\n\ty : u64 = compiler.copy(u64, mid)\n\t_ : _ = compiler.block_result(compiler.nothing)\n}\nmid : u64 = 5\n_ : void = compiler.if(c, blk, blk)\n", null), "spliced block reading value bound before splice succeeds");
}

@system unittest { // compiler.error_type absorbs cascading type errors while marking evaluation.poisoned (S-Error)
	static import doir.core.parse;
	enum builtinWithError = "type : type = {}\nblock : type = {}\nvoid : type = {}\ndeduced_type : type = {}\nnamespace : type = {}\n_ : type = {}\n"
		~ "u64 : type\n"
		~ "compiler : namespace = {\n"
		~ "\terror_type : type = {}\n"
		~ "}\n";
	enum brokenProgram = "add : (a: u64, b: u64) -> u64\n"
		~ "broken : compiler.error_type\n"
		~ "one : u64 = 1\n"
		~ "sum : u64 = add(broken, one)\n"
		~ "inferred : _ = add(broken, one)\n";
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	doir.core.positions.Positions positions;
	scope(exit) doir.core.positions.free(positions);
	immutable root = doir.core.parse.parse(store, strings, positions, brokenProgram).get.root;
	immutable builtin = doir.core.parse.parse(store, strings, positions, builtinWithError).get.root;
	immutable u64Entity = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, builtin).related[6];
	*ecrs.context.addComponent!(doir.core.components.ast.TypeDefinition)(store, u64Entity) = doir.core.components.ast.TypeDefinition(64, 64);
	auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
	scope(exit) doir.core.evaluation.free(evaluation);
	evaluation.program = root;
	assert(doir.core.evaluation.addLevel(evaluation, root), "adds program level");
	assert(doir.core.evaluation.addLevel(evaluation, builtin), "adds builtin level");
	assert(doir.core.evaluation.evaluateFile!((ref state, declaration) => evaluate(state, declaration, null))(evaluation, builtin), "evaluates builtin");
	assert(doir.core.evaluation.evaluateFile!((ref state, declaration) => evaluate(state, declaration, null))(evaluation, root), "evaluates program with poisoned placeholder");
	assert(evaluation.poisoned, "poisoned flag set by compiler.error_type");
	assert(fp.dynarray.size(evaluation.diagnostics) == 0, "error_type absorbs cascading S-Struct/I-Extern diagnostics");
	immutable inferredEntity = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, root).related[4];
	const inferredType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(store, inferredEntity);
	assert(inferredType !is null, "downstream call resolves TypeOf");
	assert(doir.core.types.through(store, inferredType.type) == u64Entity, "downstream call still infers return type u64");
}
