// SPEC: ERASE-019. The type is complete, but operator lookup changes.
#include <concepts>
#include <type_traits>

struct S { unsigned a; };
verified void early() ensures (sizeof(std::bool_constant<std::equality_comparable<S>>) <= 9u) {}

constexpr bool operator==(const S&, const S&) { return true; }
verified int f() ensures (result == 0) {
    if constexpr (std::equality_comparable<S>) { return 1; }
    return 0;
}

int main() { return f(); }
