/// Runs every module's unittests, which `-betterC` has no built-in runner for, through `fp.testing.runTests`.
/// Progress goes to the unbuffered `stderr`, so a test that hangs or aborts still shows how far the run got.
module runner;

private alias modules = imported!"std.meta".AliasSeq!(
	"doir.engine.locations",
	"doir.query",
	"doir.query.tests",
	"doir.engine.logs",
	"doir.components.query",
	"doir.components.levels",
	"doir.components.source",
	"doir.components.lowering",
	"doir.effects",
	"doir.imports",
	"doir.module_cache",
	"doir.modules",
	"doir.source",
	"doir.source.tests",
	"doir.frontend",
	"doir.peg_frontend",
	"doir.parser",
	"doir.format",
	"doir.names",
	"doir.mizu_runner",
	"doir.emit",
	"doir.comptime",
	"doir.tower",
	"doir.multitarget",
	"doir.passes",
	"doir.semantics",
	"doir.build",
	"doir.testing",
	"doir.capi",
	"doir.schedules",
	"doir.printer",
	"doir.bench",
	"doir.simulation",
	"doir.lsp.positions",
	"doir.lsp.tokens",
	"doir.lsp.semantics",
	"doir.lsp.session",
	"doir.lsp.store",
	"doir.lsp.server",
	"doir.lsp.features.actions",
	"doir.lsp.features.codelens",
	"doir.lsp.features.completion",
	"doir.lsp.features.definition",
	"doir.lsp.features.folding",
	"doir.lsp.features.formatting",
	"doir.lsp.features.highlights",
	"doir.lsp.features.hover",
	"doir.lsp.features.inlay",
	"doir.lsp.features.selection",
	"doir.lsp.features.semantic",
	"doir.lsp.features.signature",
	"doir.lsp.features.symbols",
	"doir.lsp.features.typedefinition",
	"doir.lsp.features.workspace",
);

private int runEveryTest() {
	cast(void) imported!"fp.testing".runTests!modules("doir");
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
