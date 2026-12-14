#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>

typedef uint64_t (*add_fn)(uint64_t, uint64_t);
typedef uint64_t (*unary_fn)(uint64_t);

int main(int argc, char **argv) {
	const char *path = argc > 1 ? argv[1] : "./libdoir_build_test.so";
	void *handle = dlopen(path, RTLD_NOW);
	if (!handle) {
		fprintf(stderr, "dlopen failed: %s\n", dlerror());
		return 1;
	}
	add_fn used_add = (add_fn)dlsym(handle, "used_add");
	unary_fn versioned_api = (unary_fn)dlsym(handle, "versioned_api");
	unary_fn weak_hook = (unary_fn)dlsym(handle, "weak_hook");
	void *priv = dlsym(handle, "private_scale");
	void *hid = dlsym(handle, "hidden_helper");
	if (!used_add || !versioned_api || !weak_hook) {
		fprintf(stderr, "missing exported symbol(s)\n");
		return 2;
	}
	if (priv != NULL || hid != NULL) {
		fprintf(stderr, "internal/hidden symbol leaked into .dynsym\n");
		return 3;
	}
	uint64_t r_add = used_add(10, 5);    /* 10 * 2 + 5 + 7 == 32 */
	uint64_t r_ver = versioned_api(8);   /* 8 + 42 == 50 */
	uint64_t r_wk = weak_hook(9);        /* 9 + 1 == 10 */
	if (r_add != 32 || r_ver != 50 || r_wk != 10) {
		fprintf(stderr, "so mismatch: add=%llu ver=%llu wk=%llu\n",
			(unsigned long long)r_add, (unsigned long long)r_ver, (unsigned long long)r_wk);
		return 4;
	}
	if (dlclose(handle) != 0) {
		fprintf(stderr, "dlclose failed: %s\n", dlerror());
		return 5;
	}
	puts("dlopen_so ok");
	return 0;
}
