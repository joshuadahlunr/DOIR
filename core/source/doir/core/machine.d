/// The machine the core runs on, as the core profile's intrinsic target (`T-Intrinsic`): the `machine` namespace `std` is built over, its integer, float and pointer types at this host's widths (`H-Target`), and its byte order.
/// It is DOIR source, parsed as the level below `std`, so the types are folded by the same bootstrap calls a backend's are (`H-Boot`); it supplies no code, since the core emits none until `roadmap.md` Phase 8.
///
/// Examples:
/// ---
/// static import fp.string;
/// assert(fp.string.startsWith(source, "// The machine"));
/// ---
module doir.core.machine;

@nogc nothrow:

private enum string common =
	"// The machine DOIRcore runs on (T-Intrinsic), its widths this host's (H-Target).\n" ~
	"machine : namespace = {\n" ~
	"\t%1 : compiler.pointer_sized = 1\n" ~
	"\t%8 : compiler.pointer_sized = 8\n" ~
	"\t%16 : compiler.pointer_sized = 16\n" ~
	"\t%32 : compiler.pointer_sized = 32\n" ~
	"\t%64 : compiler.pointer_sized = 64\n" ~
	"\tu1 : type = compiler.base_type(%1, %1)\n" ~
	"\tu8 : type = compiler.base_type(%8, %8)\n" ~
	"\tu16 : type = compiler.base_type(%16, %16)\n" ~
	"\tu32 : type = compiler.base_type(%32, %32)\n" ~
	"\tu64 : type = compiler.base_type(%64, %64)\n" ~
	"\ti8 : type = compiler.signed_base_type(%8, %8)\n" ~
	"\ti16 : type = compiler.signed_base_type(%16, %16)\n" ~
	"\ti32 : type = compiler.signed_base_type(%32, %32)\n" ~
	"\ti64 : type = compiler.signed_base_type(%64, %64)\n" ~
	"\tf32 : type = compiler.float_base_type(%32, %32)\n" ~
	"\tf64 : type = compiler.float_base_type(%64, %64)\n";

version(D_LP64) private enum string pointers = "\tpointer_sized : alias = u64\n\tpointer_difference : alias = i64\n";
else private enum string pointers = "\tpointer_sized : alias = u32\n\tpointer_difference : alias = i32\n";

version(LittleEndian) private enum string order = "\tbyte_order : compiler.pointer_sized = 0\n}\n";
else private enum string order = "\tbyte_order : compiler.pointer_sized = 1\n}\n";

/// The machine level's source text.
static immutable string source = common ~ pointers ~ order;
