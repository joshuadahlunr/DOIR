/* Mixed-C driver verifying DOIR `.o`, `.so`, and C11 extern globals, TLS, weak statics, and extern function calls (`I-Extern`). */
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

int32_t c_global = 99;
int32_t c_arr[4] = { 10, 20, 30, 40 };
_Thread_local int32_t c_tls = 7;

#ifndef DOIR_SKIP_WEAK_OVERRIDE
int32_t doir_weak = 55;
#endif

int32_t c_add(int32_t a, int32_t b) {
	return a + b;
}

extern int32_t doir_global;
extern int32_t doir_zero;
extern const int32_t doir_ro;
extern _Thread_local int32_t doir_tls;

extern int32_t doir_roundtrip(int32_t delta);
extern int32_t doir_get_tls(void);

struct worker_result {
	int32_t before_tls;
	int32_t after_tls;
	int32_t c_tls_after;
	int32_t doir_tls_after;
};

static void *worker_main(void *arg) {
	struct worker_result *res = (struct worker_result *)arg;
	res->before_tls = doir_get_tls();
	(void)doir_roundtrip(100);
	res->after_tls = doir_get_tls();
	res->c_tls_after = c_tls;
	res->doir_tls_after = doir_tls;
	return NULL;
}

int main(void) {
	if (doir_global != 42 || doir_zero != 0 || doir_ro != 77 || doir_tls != 11) {
		printf("bad initial exports: %d %d %d %d\n", doir_global, doir_zero, doir_ro, doir_tls);
		return 1;
	}
#ifdef DOIR_SKIP_WEAK_OVERRIDE
	int32_t expected_weak = 5;
#else
	int32_t expected_weak = 55;
#endif
	/* Sum of initial values: 99 + 30 + 7 + 42 + 0 + 77 + 11 + expected_weak = 266 + expected_weak */
	int32_t sum0 = doir_roundtrip(3);
	if (sum0 != 266 + expected_weak) {
		printf("bad sum0: %d (expected %d)\n", sum0, 266 + expected_weak);
		return 2;
	}
	if (c_global != 102 || c_tls != 10 || doir_global != 45 || doir_zero != 3 || doir_tls != 14) {
		printf("bad mutated globals: %d %d %d %d %d\n", c_global, c_tls, doir_global, doir_zero, doir_tls);
		return 3;
	}
	if (doir_get_tls() != 24) {
		printf("bad main tls sum: %d\n", doir_get_tls());
		return 4;
	}

	/* Verify TLS isolation across threads. */
	struct worker_result wr;
	memset(&wr, 0, sizeof(wr));
	pthread_t tid;
	if (pthread_create(&tid, NULL, worker_main, &wr) != 0) return 5;
	if (pthread_join(tid, NULL) != 0) return 6;

	if (wr.before_tls != 18 || wr.after_tls != 218 || wr.c_tls_after != 107 || wr.doir_tls_after != 111) {
		printf("bad worker tls: %d %d %d %d\n", wr.before_tls, wr.after_tls, wr.c_tls_after, wr.doir_tls_after);
		return 7;
	}
	/* Main thread's TLS must remain untouched, while non-TLS globals reflect worker +100. */
	if (c_tls != 10 || doir_tls != 14 || doir_get_tls() != 24 || c_global != 202 || doir_global != 145 || doir_zero != 103) {
		printf("bad post-worker state: %d %d %d %d %d %d\n", c_tls, doir_tls, doir_get_tls(), c_global, doir_global, doir_zero);
		return 8;
	}

	puts("extern_globals ok");
	return 0;
}
