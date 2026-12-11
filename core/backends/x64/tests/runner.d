/// Runs unittests for the `doir-core:x64` JIT backend plugin under `-betterC`.
module runner;

private alias modules = imported!"std.meta".AliasSeq!(
	"doir.core.backends.x64",
);

extern(C) int main() {
	cast(void) imported!"fp.testing".runTests!modules("doir-core-x64");
	return 0;
}
