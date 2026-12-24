// SPEC: CXX-001 to CXX-004, WORD-008, EXPR-001, ABI-001
#include "api.hpp"

#include <utility>

#if __cplusplus < 201103L
// libc++ gives C++98 one of these names as a macro.
#ifdef nullptr
#undef nullptr
#endif
// C++98/03 allow all these names and require the space between closing angles.
template <class T> struct constexpr {
    T value;
};
static unsigned initial() {
    constexpr<constexpr<unsigned> > nullptr = {{41u}};
    return nullptr.value.value;
}
#elif __cplusplus < 201402L
template <class... Ts> constexpr unsigned count(Ts...) {
    return sizeof...(Ts);
}
static unsigned initial() {
    static_assert(count(0, 1) == 2, "wrong pack length");
    const auto add = [](unsigned a, unsigned b) noexcept {
        return a + b;
    };
    return add(39u, count(0, 1));
}
#elif __cplusplus < 201703L
constexpr unsigned sum(unsigned n) {
    unsigned value = 0;
    for (unsigned i = 1; i <= n; ++i)
        value += i;
    return value;
}
static unsigned initial() {
    static_assert(sum(8) == 36u, "loop was not constant");
    const auto add = [base = sum(8)](auto n) {
        return base + n;
    };
    return add(5u);
}
#elif __cplusplus < 202002L
template <class... Ts> constexpr unsigned sum(Ts... xs) {
    return (xs + ...);
}
static unsigned initial() {
    return sum(20u, 21u);
}
#elif __cplusplus < 202302L
template <class T>
concept readable = requires(T x) { x + 1u; };
consteval unsigned initial() {
    return [](readable auto x) {
        return x + 1u;
    }(40u);
}
#elif __cplusplus < 202400L
constexpr unsigned initial() {
    if consteval {
        return 1u;
    } else {
        return 41u;
    }
}
static_assert(initial() == 1u);
#else
template <class... Ts> constexpr unsigned second(Ts... values) {
    return values...[1];
}
static_assert(second(0u, 41u) == 41u);
static unsigned initial() {
    return second(0u, 41u);
}
#endif

int main() {
    const std::pair<unsigned, unsigned> limits(0u, ~0u);
    if (preserve(limits.first) != 0u || preserve(limits.second) != ~0u)
        return 1;
    const mode::proof packet = {initial(), sizeof(mode::proof)};
    const mode::proof result = mode::relay(packet, &mode::read);
    if (read(result) != 42u || result.width != sizeof(packet) || read(packet) != 41u)
        return 2;
    try {
        mode::relay(result, 0);
    } catch (unsigned value) {
        return value == 42u ? 0 : 3;
    }
    return 4;
}
