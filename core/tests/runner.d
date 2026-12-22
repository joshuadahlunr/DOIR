/// Runs every module's unittests, which `-betterC` has no built-in runner for, through `fp.testing.runTests`.
/// Progress goes to the unbuffered `stderr`, so a test that hangs or aborts still shows how far the run got.
module runner;

private alias modules = imported!"std.meta".AliasSeq!(
	"doir.core.limits",
	"doir.core.strings",
	"doir.core.positions",
	"doir.core.logs",
	"doir.core.diagnostics",
	"doir.core.testing",
	"doir.core.syntax.lexer",
	"doir.core.syntax.parser",
	"doir.core.components.ast",
	"doir.core.components.types",
	"doir.core.components.source",
	"doir.core.components.effects",
	"doir.core.builders",
	"doir.core.parse",
	"doir.core.locations",
	"doir.core.evaluation",
	"doir.core.components.semantics",
	"doir.core.components.lowering",
	"doir.core.resolution",
	"doir.core.paste",
	"doir.core.imports",
	"doir.core.modules_codec",
	"doir.core.modules",
	"doir.core.machine",
	"doir.core.types",
	"doir.core.modifiers",
	"doir.core.bootstrap",
	"doir.core.primitives",
	"doir.core.wide_numbers",
	"doir.core.std.numbers",
	"doir.core.std.vector",
	"doir.core.std.memory",
	"doir.core.std.os",
	"doir.core.typing",
	"doir.core.host_names",
	"doir.core.attributes",
	"doir.core.verify",
	"doir.core.ir_builder",
	"doir.core.host",
	"doir.core.compiles",
	"doir.core.folding",
	"doir.core.profile",
	"doir.core.semantics",
	"doir.core.lowering",
	"doir.core.regalloc",
	"doir.core.emission",
	"doir.core.jit_loader",
	"doir.core.emit",
	"doir.core.mizu_jit",
	"doir.core.jit",
	"doir.core.jit_native",
	"doir.core.comptime",
	"doir.core.capi",
	"doir.core.capi_builder",
);

private int runEveryTest() {
	cast(void) imported!"fp.testing".runTests!modules("doir-core");
	return 0;
}

// `tools/coverage.py` builds this as ordinary D, since `-cov` registers its counters through druntime, which needs druntime's own `main`.
version(DoirCoverage) {
	// Stops druntime running every unittest itself before `main` runs them again.
	shared static this() {
		static import core.runtime;
		core.runtime.Runtime.extendedModuleUnitTester = () => core.runtime.UnitTestResult(0, 0, true, false);
	}

	int main() { return runEveryTest(); }
} else
	extern(C) int main() { return runEveryTest(); }
