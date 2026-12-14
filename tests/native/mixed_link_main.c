#include <stdint.h>
#include <stdio.h>

extern uint64_t used_add(uint64_t a, uint64_t b);
extern uint64_t weak_hook(uint64_t x);
extern uint64_t hidden_helper(uint64_t x);
extern uint64_t comdat_fn(uint64_t x);

/* Strong definition overriding DOIR's weak `weak_hook` (`STB_WEAK`). */
uint64_t weak_hook(uint64_t x) {
	return x + 100;
}

int main(void) {
	uint64_t r_add = used_add(10, 5);      /* 10 * 2 + 5 + 7 (init_ctor) == 32 */
	uint64_t r_weak = weak_hook(9);        /* 9 + 100 == 109 */
	uint64_t r_hid = hidden_helper(4);     /* 4 + 10 == 14 */
	uint64_t r_com = comdat_fn(6);         /* 6 * 5 == 30 */
	if (r_add != 32 || r_weak != 109 || r_hid != 14 || r_com != 30) {
		fprintf(stderr, "mismatch: add=%llu weak=%llu hid=%llu com=%llu\n",
			(unsigned long long)r_add, (unsigned long long)r_weak,
			(unsigned long long)r_hid, (unsigned long long)r_com);
		return 1;
	}
	puts("mixed_link ok");
	return 0;
}
