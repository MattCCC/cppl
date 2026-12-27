// SPEC: ERASE-019. Completing S changes the trait even through an alias.
#include <type_traits>

struct S;
using Ref = const S&;
#ifndef COMPLETE_FIRST
verified void early() ensures (sizeof(std::is_convertible<Ref, unsigned>) <= 9u) {}
#endif

struct S {
    unsigned a;
    constexpr operator unsigned() const { return a; }
};

#ifdef COMPLETE_FIRST
verified void early() ensures (sizeof(std::is_convertible<Ref, unsigned>) <= 9u) {}
verified int f() ensures (result == 1) {
#else
verified int f() ensures (result == 0) {
#endif
    if constexpr (std::is_convertible<Ref, unsigned>::value) { return 1; }
    return 0;
}

int main() { return f(); }
