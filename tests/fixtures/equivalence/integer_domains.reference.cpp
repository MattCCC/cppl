// Ordinary C++: `integer_domains.cpp` erased by hand as SPEC.md Annex M says it
// erases. Every Law is gone whole, every clause is gone, and the ghost
// declaration with them: @Z and @N have no runtime representation, so no trace
// of either is left (CXXTYPE-004). `verified` leaves its functions as written.
#include <cstdio>

int add(int a, int b) {
    return a + b;
}

unsigned predecessor(unsigned a) {
    return a - 1u;
}

int main() {
    std::printf("%d %u\n", add(40, 2), predecessor(42u));
    return 0;
}
