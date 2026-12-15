#include <complex.h>
#include <math.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>

__extension__ typedef unsigned __int128 u128;
__extension__ typedef __int128 i128;

typedef struct {
	long double x;
} SingleLD;

typedef union {
	long double a;
	u128 b;
} UnionLD;

typedef struct {
	long double re;
	long double im;
} PairLD;

extern u128 doir_add_u128(u128 a, u128 b);
extern i128 doir_sum_i128_4(i128 a, i128 b, i128 c, i128 d);
extern long double doir_fma_f80(long double a, long double b, long double c);
extern long double doir_mixed_align_f80(int64_t p0, int64_t p1, int64_t p2, int64_t p3, int64_t p4, int64_t p5, int64_t p6, long double x);
extern SingleLD doir_single_ld(SingleLD s);
extern UnionLD doir_union_ld(UnionLD u);
extern PairLD doir_pair_ld(PairLD p);
extern long double _Complex doir_complex_ld_add(long double _Complex a, long double _Complex b);
extern double _Complex doir_complex_f64_mul(double _Complex a, double _Complex b);
extern int64_t doir_roundtrip_c(u128 u_a, u128 u_b, long double _Complex z);
extern int64_t doir_var_wide_c(int32_t tag, ...);

u128 c_mul_u128(u128 a, u128 b) {
	return a * b;
}

long double c_div_f80(long double a, long double b) {
	return a / b;
}

long double _Complex c_conj_cld(long double _Complex z) {
	return creall(z) - cimagl(z) * (long double _Complex)I;
}

PairLD c_make_pair_ld(long double a, long double b) {
	PairLD out = { a, b };
	return out;
}

int main(void) {
	// 1. u128 in rdi:rsi, rdx:rcx -> rax:rdx.
	u128 ua = ((u128)3 << 64) | 0xFFFFFFFFFFFFFFFFULL;
	u128 ub = ((u128)5 << 64) | 10ULL;
	u128 us = doir_add_u128(ua, ub);
	if (us != (((u128)9 << 64) | 9ULL)) {
		fprintf(stderr, "doir_add_u128 failed\n");
		return 1;
	}

	// 2. i128 across 6 GPRs + 16B-aligned stack overflow.
	i128 sa = (i128)(((u128)1 << 64) | 100ULL);
	i128 sb = -(i128)(((u128)2 << 64) | 50ULL);
	i128 sc = (i128)(((u128)4 << 64) | 20ULL);
	i128 sd = -(i128)(((u128)1 << 64) | 70ULL);
	i128 ss = doir_sum_i128_4(sa, sb, sc, sd);
	if (ss != (i128)((u128)2 << 64)) {
		fprintf(stderr, "doir_sum_i128_4 failed\n");
		return 2;
	}

	// 3. f80 stack passing + x87 st(0) return with full 64-bit significand precision.
	long double ld_res = doir_fma_f80(1.0L, 1.0L, 1e-18L);
	if (!(ld_res > 1.0L) || fabsl(ld_res - (1.0L + 1e-18L)) > 1e-19L) {
		fprintf(stderr, "doir_fma_f80 precision failed: %.21Lg\n", ld_res);
		return 3;
	}

	// 4. Odd 8-byte stack arg forcing 16B alignment pad before long double on stack.
	long double mix_ld = doir_mixed_align_f80(1, 2, 3, 4, 5, 6, 7, 100.5L);
	if (mix_ld != 128.5L) {
		fprintf(stderr, "doir_mixed_align_f80 = %.10Lg, expected 128.5\n", mix_ld);
		return 4;
	}

	// 5. struct { long double x; } -> stack arg, x87 st(0) return.
	SingleLD s_in = { 21.25L };
	SingleLD s_out = doir_single_ld(s_in);
	if (s_out.x != 42.5L) {
		fprintf(stderr, "doir_single_ld = %.10Lg, expected 42.5\n", s_out.x);
		return 5;
	}

	// 6. union { long double a; u128 b; } -> INTEGER/INTEGER (rdi:rsi -> rax:rdx).
	UnionLD u_in;
	u_in.b = ((u128)0x1234 << 64) | 0xFFFFFFFFFFFFFFFFULL;
	UnionLD u_out = doir_union_ld(u_in);
	if (u_out.b != ((u128)0x1235 << 64)) {
		fprintf(stderr, "doir_union_ld failed\n");
		return 6;
	}

	// 7. Plain struct { long double re; long double im; } -> hidden sret.
	PairLD p_in = { 12.5L, 34.25L };
	PairLD p_out = doir_pair_ld(p_in);
	if (p_out.re != 34.25L || p_out.im != 12.5L) {
		fprintf(stderr, "doir_pair_ld = {%.6Lg, %.6Lg}\n", p_out.re, p_out.im);
		return 7;
	}

	// 8. long double _Complex -> stack args, x87 st(0) + st(1) return (NOT sret).
	long double _Complex ca = 10.5L + 20.25L * (long double _Complex)I;
	long double _Complex cb = 3.25L - 5.75L * (long double _Complex)I;
	long double _Complex cs = doir_complex_ld_add(ca, cb);
	if (creall(cs) != 13.75L || cimagl(cs) != 14.5L) {
		fprintf(stderr, "doir_complex_ld_add = %.6Lg + %.6Lgi\n", creall(cs), cimagl(cs));
		return 8;
	}

	// 9. double _Complex -> xmm0/xmm1.
	double _Complex da = 3.0 + 4.0 * I;
	double _Complex db = 1.0 + 2.0 * I;
	double _Complex dm = doir_complex_f64_mul(da, db);
	if (creal(dm) != -5.0 || cimag(dm) != 10.0) {
		fprintf(stderr, "doir_complex_f64_mul = %.6g + %.6gi\n", creal(dm), cimag(dm));
		return 9;
	}

	// 10. DOIR calling C callbacks returning u128, long double, long double _Complex, and PairLD (sret).
	// u_a * u_b = 7 * 9 = 63; conj(20 + 6i) = 20 - 6i; half_re = 10; pair sum = 10 - 6 = 4 => 67.
	int64_t rt = doir_roundtrip_c((u128)7, (u128)9, 20.0L + 6.0L * (long double _Complex)I);
	if (rt != 67) {
		fprintf(stderr, "doir_roundtrip_c = %lld, expected 67\n", (long long)rt);
		return 10;
	}

	// 11. Variadic u128 (in regs + overflowing to 16B stack) and long double (16B stack).
	// tag=5, u0=(1<<64)+10, u1=(2<<64)+20, g_fill=7, u_ovf=(3<<64)+30, ld_ovf=40.0L.
	// sum_u = (6<<64)+60 => hi=6, lo=60; total = 5 + 7 + 60 + 6 + 40 = 118.
	int64_t vw = doir_var_wide_c(
		5,
		(((u128)1 << 64) | 10ULL),
		(((u128)2 << 64) | 20ULL),
		(int64_t)7,
		(((u128)3 << 64) | 30ULL),
		40.0L
	);
	if (vw != 118) {
		fprintf(stderr, "doir_var_wide_c = %lld, expected 118\n", (long long)vw);
		return 11;
	}

	puts("wide_abi_host ok");
	return 0;
}
