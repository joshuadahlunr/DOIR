#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef struct {
	int64_t tag;
	double weight;
} MixPair;

typedef struct {
	int64_t a;
	int64_t b;
	int64_t c;
} BigTriple;

typedef int64_t (*var_sum_fn)(int32_t, ...);

extern int64_t doir_var_sum(int32_t count, ...);
extern int64_t doir_var_mix(int32_t tag, ...);
extern int32_t doir_var_vfmt(char *buf, size_t cap, const char *fmt, ...);
extern var_sum_fn doir_get_var_sum_fp(void);

int64_t c_host_vsum(int32_t count, va_list ap) {
	int64_t sum = 0;
	for (int32_t i = 0; i < count; ++i)
		sum += va_arg(ap, int64_t);
	return sum;
}

int main(void) {
	// 1. 20 variadic i64 args (>6 GPR, >16 total): DOIR + c_host_vsum via va_copy = 2 * 210 = 420.
	int64_t s20 = doir_var_sum(
		20,
		(int64_t)1, (int64_t)2, (int64_t)3, (int64_t)4, (int64_t)5,
		(int64_t)6, (int64_t)7, (int64_t)8, (int64_t)9, (int64_t)10,
		(int64_t)11, (int64_t)12, (int64_t)13, (int64_t)14, (int64_t)15,
		(int64_t)16, (int64_t)17, (int64_t)18, (int64_t)19, (int64_t)20
	);
	if (s20 != 420) {
		fprintf(stderr, "doir_var_sum(20) = %lld, expected 420\n", (long long)s20);
		return 1;
	}

	// 2. Indirect variadic call through function pointer returned by DOIR.
	var_sum_fn fp = doir_get_var_sum_fp();
	int64_t s_ind = fp(4, (int64_t)10, (int64_t)20, (int64_t)30, (int64_t)40);
	if (s_ind != 200) {
		fprintf(stderr, "indirect doir_var_sum(4) = %lld, expected 200\n", (long long)s_ind);
		return 2;
	}

	// 3. Mixed promoted scalars + <=16B struct + 24B MEMORY struct + 10 extra doubles (>8 XMM).
	// tag=10, s8=-7, u16=500, f32=1.5f, f64=2.25, mp={100, 3.25}, bt={11, 22, 33}, 10 doubles=1..10 (55.0).
	// ints: 10 - 7 + 500 + 100 + 11 + 22 + 33 = 669; floats: 1.5 + 2.25 + 3.25 + 55.0 = 62.0 => 731.
	MixPair mp = { 100, 3.25 };
	BigTriple bt = { 11, 22, 33 };
	int64_t mix = doir_var_mix(
		10, (signed char)-7, (unsigned short)500, 1.5f, 2.25, mp, bt,
		1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0, 9.0, 10.0
	);
	if (mix != 731) {
		fprintf(stderr, "doir_var_mix = %lld, expected 731\n", (long long)mix);
		return 3;
	}

	// 4. DOIR variadic wrapper forwarding va_list into libc vsnprintf.
	char buf[64];
	int32_t n = doir_var_vfmt(buf, sizeof(buf), "%d:%s:%.1f", 7, "ok", 4.5);
	if (n != 8 || strcmp(buf, "7:ok:4.5") != 0) {
		fprintf(stderr, "doir_var_vfmt = %d (%s), expected 8 (7:ok:4.5)\n", (int)n, buf);
		return 4;
	}

	puts("variadic_host ok");
	return 0;
}
