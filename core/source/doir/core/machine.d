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
	"\t%128 : compiler.pointer_sized = 128\n" ~
	"\tu1 : type = compiler.base_type(%1, %1)\n" ~
	"\tu8 : type = compiler.base_type(%8, %8)\n" ~
	"\tu16 : type = compiler.base_type(%16, %16)\n" ~
	"\tu32 : type = compiler.base_type(%32, %32)\n" ~
	"\tu64 : type = compiler.base_type(%64, %64)\n" ~
	"\tu128 : type = compiler.base_type(%128, %128)\n" ~
	"\ti8 : type = compiler.signed_base_type(%8, %8)\n" ~
	"\ti16 : type = compiler.signed_base_type(%16, %16)\n" ~
	"\ti32 : type = compiler.signed_base_type(%32, %32)\n" ~
	"\ti64 : type = compiler.signed_base_type(%64, %64)\n" ~
	"\ti128 : type = compiler.signed_base_type(%128, %128)\n" ~
	"\tf16 : type = compiler.float_base_type(%16, %16)\n" ~
	"\tbf16 : type = compiler.bfloat_base_type(%16, %16)\n" ~
	"\tf32 : type = compiler.float_base_type(%32, %32)\n" ~
	"\tf64 : type = compiler.float_base_type(%64, %64)\n" ~
	"\tf80 : type = compiler.extended_float_base_type(%128, %128)\n" ~
	"\tva_list : type = {\n\t\targs_ptr : u64\n\t\toffset : u64\n\t\ttotal_bytes : u64\n\t}\n";

private enum string pointers = size_t.sizeof == 8
	? "\tpointer_sized : alias = u64\n\tpointer_difference : alias = i64\n"
	: "\tpointer_sized : alias = u32\n\tpointer_difference : alias = i32\n";

private enum string order = () {
	version(LittleEndian) return "\tbyte_order : compiler.pointer_sized = 0\n}\n";
	else return "\tbyte_order : compiler.pointer_sized = 1\n}\n";
}();

/// The machine level's source text.
static immutable string source = common ~ pointers ~ order;

@system unittest {
	static import fp.string;
	static if (size_t.sizeof == 8) {
		assert(fp.string.contains(source, "pointer_sized : alias = u64", 0), "64-bit host uses u64 for pointer_sized");
		assert(fp.string.contains(source, "pointer_difference : alias = i64", 0), "64-bit host uses i64 for pointer_difference");
	} else {
		assert(fp.string.contains(source, "pointer_sized : alias = u32", 0), "32-bit host uses u32 for pointer_sized");
		assert(fp.string.contains(source, "pointer_difference : alias = i32", 0), "32-bit host uses i32 for pointer_difference");
	}
	version(LittleEndian) assert(fp.string.contains(source, "byte_order : compiler.pointer_sized = 0", 0), "little-endian host sets byte_order to 0");
	else assert(fp.string.contains(source, "byte_order : compiler.pointer_sized = 1", 0), "big-endian host sets byte_order to 1");
}
