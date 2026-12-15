#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef int32_t (*bin_fn_t)(int32_t, int32_t);

typedef struct {
	bin_fn_t add_fn;
	bin_fn_t sub_fn;
} Ops;

typedef struct Node {
	struct Node *next;
	int32_t val;
} Node;

typedef struct {
	const char *name;
	bin_fn_t op;
	int32_t *ext_elem;
	int32_t tag;
} Desc;

int32_t c_host_arr[4] = { 10, 200, 300, 400 };

extern const Ops doir_ops;
extern Node doir_node;
extern int32_t *doir_ext_ref;
extern const Desc doir_desc;
extern int32_t doir_check_relocs(int32_t x, int32_t y);

int main(void) {
	if (!doir_ops.add_fn || !doir_ops.sub_fn) {
		fprintf(stderr, "null vtable entry in doir_ops\n");
		return 1;
	}
	if (doir_ops.add_fn(12, 30) != 42 || doir_ops.sub_fn(50, 8) != 42) {
		fprintf(stderr, "doir_ops call mismatch\n");
		return 2;
	}
	if (doir_node.next != &doir_node || doir_node.val != 99) {
		fprintf(stderr, "doir_node self-ref mismatch: next=%p self=%p val=%d\n",
			(void *)doir_node.next, (void *)&doir_node, doir_node.val);
		return 3;
	}
	if (doir_ext_ref != &c_host_arr[2] || *doir_ext_ref != 300) {
		fprintf(stderr, "doir_ext_ref mismatch: ptr=%p expected=%p\n",
			(void *)doir_ext_ref, (void *)&c_host_arr[2]);
		return 4;
	}
	if (!doir_desc.name || strcmp(doir_desc.name, "doir-reloc") != 0) {
		fprintf(stderr, "doir_desc.name mismatch\n");
		return 5;
	}
	if (!doir_desc.op || doir_desc.op(100, 37) != 63) {
		fprintf(stderr, "doir_desc.op mismatch\n");
		return 6;
	}
	if (doir_desc.ext_elem != &c_host_arr[1] || doir_desc.tag != 55) {
		fprintf(stderr, "doir_desc.ext_elem or tag mismatch\n");
		return 7;
	}

	c_host_arr[1] = 205;
	c_host_arr[2] = 310;
	doir_node.val = 101;
	// Expected: (25+15) + (25-15) + 101 + 310 + 'd'(100) + 205 + 55 = 40 + 10 + 101 + 310 + 100 + 205 + 55 = 821
	int32_t got = doir_check_relocs(25, 15);
	if (got != 821) {
		fprintf(stderr, "doir_check_relocs returned %d, expected 821\n", got);
		return 8;
	}
	return 0;
}
