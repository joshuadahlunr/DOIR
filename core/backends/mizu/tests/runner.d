/// Runs unittests for the `doir-core:mizu` JIT backend plugin under `-betterC`.
module runner;

private alias modules = imported!"std.meta".AliasSeq!(
	"doir.core.backends.mizu",
);

extern(C) int main() {
	cast(void) imported!"fp.testing".runTests!modules("doir-core-mizu");
	return 0;
}
