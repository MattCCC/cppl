// SPEC: WORD-003, WORD-006, WORD-008, WORD-009, WORD-015, WORD-018, CXX-001, FFI-011.
// Clang accepts these attributes and assembler labels on ordinary objects.
// A macro may supply the type or the attribute after preprocessing.
#include <cstdio>

using verified = int;
using pure = long;
using unsafe = short;
using ghost = int;

#define COUNT_TYPE verified
#define KEEP __attribute__((used))
COUNT_TYPE first KEEP = 4;
pure second __attribute__((aligned(16))) KEEP = 5;
unsafe third __asm__("cppl_third") = 6;
extern "C" ghost fourth;
ghost fourth = 7;
KEEP ghost fifth = 8;

struct data {
    verified value;
};
constexpr bool match(data x, int n) {
    return x.value == n;
}

int main() {
    std::printf("%d %ld %d %d %d\n", first, second, third, fourth, fifth);
    return match({first + static_cast<int>(second) + third + fourth + fifth}, 30) ? 0 : 1;
}
