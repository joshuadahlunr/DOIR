#include <stdint.h>

typedef struct {
	_Alignas(16) int32_t a;
} Pad16;

typedef struct {
	uint64_t words[80];
} Big640;

typedef struct {
	_Alignas(32) int64_t a[4];
} Aligned32;

Pad16 c_bump_pad16(Pad16 x) {
	Pad16 out = { x.a + 100 };
	return out;
}

uint64_t c_sum_big640(Big640 b) {
	return b.words[0] + b.words[63] + b.words[64] + b.words[79];
}

int64_t c_check_aligned32(int64_t a0, int64_t a1, int64_t a2, int64_t a3, int64_t a4, int64_t a5, int64_t s1, Aligned32 b) {
	return a0 + a1 + a2 + a3 + a4 + a5 + s1 * 10 + b.a[0] * 100 + b.a[3] * 1000;
}

/* Passes narrow integers with deliberately dirty upper register/stack bits to verify callee normalization. */
int64_t c_call_dirty_narrow(void *fn_ptr) {
	typedef int64_t (*raw_fn_t)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
	raw_fn_t fn = (raw_fn_t)fn_ptr;
	/* arg0 = (int32_t)-1 with dirty upper 32 bits; arg1 = (int8_t)-5 with dirty upper 56 bits;
	 * arg6 (stack 0) = (int32_t)-7 with dirty upper 32 bits; arg7 (stack 1) = (uint8_t)3 with dirty upper 56 bits. */
	return fn(
		0xDEAD0000FFFFFFFFULL,
		0xBEEF12345678FFFBULL,
		0ULL, 0ULL, 0ULL, 0ULL,
		0xCAFE0000FFFFFFF9ULL,
		0xABCD123456780003ULL
	);
}
