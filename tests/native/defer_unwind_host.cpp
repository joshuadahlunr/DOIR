#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <stdexcept>
#include <string>
#include <vector>

namespace {

std::vector<int> g_trace;

void check_trace(const char* label, const std::vector<int>& expected) {
	if (g_trace != expected) {
		std::fprintf(stderr, "defer_unwind_host: %s trace mismatch\n  got:     ", label);
		for (int v : g_trace) {
			std::fprintf(stderr, " %d", v);
		}
		std::fprintf(stderr, "\n  expected:");
		for (int v : expected) {
			std::fprintf(stderr, " %d", v);
		}
		std::fprintf(stderr, "\n");
		std::exit(1);
	}
}

__attribute__((noinline)) int mix_live_regs(int a, int b, int c, int d, int e) {
	return a * 3 + b * 5 + c * 7 + d * 11 + e * 13;
}

} // namespace

extern "C" {

void cpp_nothrow_log(int tag) noexcept {
	g_trace.push_back(tag);
}

void cpp_maybe_throw(int mode, int step) {
	if (step == 1) {
		g_trace.push_back(100);
		if (mode == 1) {
			throw std::runtime_error("step1");
		}
	} else if (step == 2) {
		g_trace.push_back(200);
		if (mode == 2) {
			throw std::runtime_error("step2");
		}
	} else if (step == 3) {
		g_trace.push_back(300);
		if (mode == 3) {
			throw std::runtime_error("step3");
		}
	} else if (step == 4) {
		g_trace.push_back(400);
		if (mode == 4) {
			throw std::runtime_error("step4");
		}
	} else if (step == 50 || step == 51) {
		int iter = step - 50;
		g_trace.push_back(500 + iter);
		if (mode == 5 && iter == 1) {
			throw std::runtime_error("step5");
		}
	} else if (step == 6) {
		g_trace.push_back(600);
		if (mode == 6) {
			throw std::runtime_error("step6");
		}
	} else if (step == 7) {
		g_trace.push_back(700);
		if (mode == 7) {
			throw std::runtime_error("step7");
		}
	}
}

int doir_run_defers(int mode, void (*cb)(int, int));
int doir_noexcept_only(int x);

} // extern "C"

int main() {
	// Keep 5 live values across every unwind to verify callee-saved GPR restoration (`rbx`, `r12`..`r15`).
	int s1 = mix_live_regs(1, 2, 3, 4, 5);
	int s2 = mix_live_regs(2, 3, 4, 5, 6);
	int s3 = mix_live_regs(3, 4, 5, 6, 7);
	int s4 = mix_live_regs(4, 5, 6, 7, 8);
	int s5 = mix_live_regs(5, 6, 7, 8, 9);

	g_trace.clear();
	int r0 = doir_run_defers(0, &cpp_maybe_throw);
	if (r0 != 66) {
		std::fprintf(stderr, "defer_unwind_host: mode=0 ret=%d, expected 66\n", r0);
		return 1;
	}
	check_trace("mode=0", {100, 200, 300, 33, 22, 400, 500, 40, 501, 41, 600, 700, 11});

	struct Case {
		int mode;
		const char* what;
		std::vector<int> trace;
	};
	const Case cases[] = {
		{1, "step1", {100, 11}},
		{2, "step2", {100, 200, 22, 11}},
		{3, "step3", {100, 200, 300, 33, 22, 11}},
		{4, "step4", {100, 200, 300, 33, 22, 400, 11}},
		{5, "step5", {100, 200, 300, 33, 22, 400, 500, 40, 501, 41, 11}},
		{6, "step6", {100, 200, 300, 33, 22, 400, 500, 40, 501, 41, 600, 11}},
		{7, "step7", {100, 200, 300, 33, 22, 400, 500, 40, 501, 41, 600, 700, 11}},
	};

	for (const Case& item : cases) {
		g_trace.clear();
		std::string caught;
		try {
			(void)doir_run_defers(item.mode, &cpp_maybe_throw);
			std::fprintf(stderr, "defer_unwind_host: mode=%d did not throw\n", item.mode);
			return 1;
		} catch (const std::runtime_error& err) {
			caught = err.what();
		}
		if (caught != item.what) {
			std::fprintf(stderr, "defer_unwind_host: mode=%d caught %s, expected %s\n", item.mode, caught.c_str(), item.what);
			return 1;
		}
		check_trace(item.what, item.trace);
	}

	g_trace.clear();
	int r_noex = doir_noexcept_only(9);
	if (r_noex != 14) {
		std::fprintf(stderr, "defer_unwind_host: noexcept ret=%d, expected 14\n", r_noex);
		return 1;
	}
	check_trace("noexcept", {8, 7});

	int checksum = mix_live_regs(s1, s2, s3, s4, s5);
	int expected_checksum = mix_live_regs(143, 182, 221, 260, 299);
	if (checksum != expected_checksum) {
		std::fprintf(stderr, "defer_unwind_host: callee-saved corruption (%d != %d)\n", checksum, expected_checksum);
		return 1;
	}
	std::printf("defer_unwind_host ok\n");
	return 0;
}
