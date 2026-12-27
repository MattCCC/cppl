// SPEC: ERASE-005, ERASE-018. Each query can be folded before the
// verifier sees a reference to the generated declaration.
#ifndef QUERY
#define QUERY 1
#endif

#if QUERY == 1
type Low = unsigned where (sizeof(__func__) < 16u || self < 10u);
verified unsigned f(unsigned x) ensures (result < 10u) {
    if (validate<Low>(x)) { return x; }
    return 0u;
}
#elif QUERY == 2
verified bool f() ensures (result == (sizeof(__func__) == 2u)) { return false; }
#elif QUERY == 3
type Below(unsigned n) = unsigned where (self < n);
verified auto f(const unsigned n) -> Below<n> expects (n > 0u) {
    return sizeof(__PRETTY_FUNCTION__) < 40u ? n : 0u;
}
#elif QUERY == 4
#include <type_traits>
#define LIMIT __builtin_COLUMN()
type Below = unsigned long where (self < std::integral_constant<unsigned long, LIMIT>::value);
verified unsigned long f(unsigned long x) ensures (result < 90u) {
    if (validate<Below>(x)) { return x; }
    return 0u;
}
#else
#include <source_location>
#include <type_traits>
using Position = std::source_location;
type Above = unsigned long
    where (self > std::integral_constant<unsigned long, Position::current().line()>::value);
#endif
