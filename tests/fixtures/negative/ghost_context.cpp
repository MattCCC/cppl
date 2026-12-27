// SPEC: GHOST-002, ERASE-005. A declaration hidden from the ordinary
// expression walk can still affect an observable constant.
#ifndef QUERY
#define QUERY 1
#endif

#if QUERY == 0
constexpr unsigned x = 1u;
verified unsigned long f(unsigned input) ensures (result == 1u) {
    if (input != 0u) {
        ghost constexpr unsigned x = 2u;
        ghost unsigned copy = x;
    }
    alignas(x) unsigned char a = 0u;
    return alignof(a);
}
#elif QUERY <= 4
constexpr unsigned x = 1u;
verified unsigned long f() ensures (result == 2u) {
    ghost constexpr unsigned x = 2u;
#if QUERY == 1
    auto g = []<unsigned N = x>() { return N; };
    return g();
#elif QUERY == 2
    auto g = []() noexcept(x == 2u) { return 1u; };
    return noexcept(g()) ? 2u : 1u;
#elif QUERY == 3
    return sizeof(unsigned _BitInt(8 * x));
#else
    alignas(x) unsigned char a = 0u;
    return alignof(a);
#endif
}
#elif QUERY == 5
verified unsigned long f(unsigned x, unsigned y) ensures (result == 8u) {
    return sizeof([=] { ghost unsigned k = y; return x; });
}
#elif QUERY == 6
#include <type_traits>
verified bool f(unsigned y) ensures (!result) {
    return std::is_empty<decltype([=] { ghost unsigned k = y; return 1u; })>::value;
}
#elif QUERY == 7
pure unsigned hidden(unsigned x) { return x; }
verified bool f() ensures (!result) {
    return noexcept(({ ghost unsigned k = hidden(1u); 1u; }));
}
#else
pure unsigned hidden(unsigned x) { return x; }
verified constexpr unsigned one(unsigned x) ensures (result == 1u) {
    ghost unsigned k = x > 100u ? 0u : hidden(x);
    return 1u;
}
template <unsigned N> struct Holds { using type = int; };
template <class T> constexpr unsigned constant(typename Holds<one(sizeof(T))>::type) { return 1u; }
template <class T> constexpr unsigned constant(...) { return 0u; }
verified unsigned f() ensures (result == 0u) {
    if constexpr (constant<int>(0) == 1u) { return 1u; }
    return 0u;
}
#endif
