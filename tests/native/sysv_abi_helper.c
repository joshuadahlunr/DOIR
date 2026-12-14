#include <stdint.h>

typedef struct { int32_t a; int32_t b; } Int8;
typedef struct { int32_t a; int32_t b; int32_t c; } Int12;
typedef struct { int64_t a; int64_t b; } Int16;
typedef struct { double x; double y; } Flt16;
typedef struct { float a; float b; float c; float d; } Vec4f;
typedef struct { int64_t k; double v; } MixIF;
typedef struct { double v; int64_t k; } MixFI;
typedef struct { int32_t a; float b; double c; } MixSub;
typedef struct { int64_t a; int64_t b; int64_t c; } Big24;
typedef struct { double a; double b; double c; double d; } Big32;

Int8 c_add_int8(Int8 x, Int8 y) {
	Int8 out = { x.a + y.a, x.b + y.b };
	return out;
}

Int12 c_add_int12(Int12 x, Int12 y) {
	Int12 out = { x.a + y.a, x.b + y.b, x.c + y.c };
	return out;
}

Int16 c_add_int16(Int16 x, Int16 y) {
	Int16 out = { x.a + y.a, x.b + y.b };
	return out;
}

Flt16 c_add_flt16(Flt16 x, Flt16 y) {
	Flt16 out = { x.x + y.x, x.y + y.y };
	return out;
}

Vec4f c_add_vec4f(Vec4f x, Vec4f y) {
	Vec4f out = { x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d };
	return out;
}

MixIF c_bump_mix_if(MixIF m, int64_t dk, double dv) {
	MixIF out = { m.k + dk, m.v + dv };
	return out;
}

MixFI c_bump_mix_fi(MixFI m, double dv, int64_t dk) {
	MixFI out = { m.v + dv, m.k + dk };
	return out;
}

MixSub c_bump_mix_sub(MixSub m) {
	MixSub out = { m.a + 10, m.b + 0.5f, m.c + 2.25 };
	return out;
}

int64_t c_check_rollback(int64_t a0, int64_t a1, int64_t a2, int64_t a3, int64_t a4, Int16 rolled, int64_t a5) {
	return a0 * 1 + a1 * 2 + a2 * 3 + a3 * 4 + a4 * 5 + rolled.a * 10 + rolled.b * 20 + a5 * 100;
}

Big24 c_add_big24(Big24 x, Big24 y) {
	Big24 out = { x.a + y.a, x.b + y.b, x.c + y.c };
	return out;
}

Big32 c_add_big32(Big32 x, Big32 y) {
	Big32 out = { x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d };
	return out;
}

Big24 c_invoke_doir_big24(Big24 (*cb)(MixFI, Big24), MixFI m, Big24 b) {
	return cb(m, b);
}

MixFI c_invoke_doir_mix_fi(MixFI (*cb)(MixIF, Int12), MixIF m, Int12 v) {
	return cb(m, v);
}
