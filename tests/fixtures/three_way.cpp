// SPEC: CONSTRUCT-044, COVERAGE-017
// A three-way comparison (C++ [expr.spaceship]): the result of a built-in
// `<=>` on integers, `bool` values and enumerations, tested against literal 0
// by a comparison operator, on either side, or by `std::is_lt` and its kin.
// Each test holds exactly when the same relation holds between the operands
// as Clang converted them. The refused counterparts are
// `negative/three_way_*.cpp`, driven by `negative/three_way.sh`.
#include <compare>
#include <cstdio>

enum class Level : unsigned char { low, middle, high };
enum Shade : int { light, dark };

verified unsigned order(unsigned a, unsigned b)
    ensures ((a < b && result == 0u) || (a == b && result == 1u) || (a > b && result == 2u))
{
    if ((a <=> b) < 0) {
        return 0u;
    }
    if ((a <=> b) == 0) {
        return 1u;
    }
    return 2u;
}

verified bool not_equal(int a, int b)
    ensures (result == (a != b))
{
    return (a <=> b) != 0;
}

verified bool at_most(int a, int b)
    ensures (result == (a <= b))
{
    return (a <=> b) <= 0;
}

verified bool at_least(int a, int b)
    ensures (result == (a >= b))
{
    return (a <=> b) >= 0;
}

// With the 0 on the left, `0 < (a <=> b)` holds when `a > b`.
verified bool zero_first(int a, int b)
    ensures (result == (a > b))
{
    return 0 < (a <=> b);
}

verified bool zero_first_equal(int a, int b)
    ensures (result == (a == b))
{
    return 0 == (a <=> b);
}

// Operands of different widths are compared after the usual arithmetic
// conversions Clang applies: `int` to `long`.
verified bool widened(int a, long b)
    ensures (result == (a > b))
{
    return (a <=> b) > 0;
}

verified bool flags(bool p, bool q)
    ensures (result == (p < q))
{
    return (p <=> q) < 0;
}

// A scoped enumeration's values are compared as values of its underlying
// type, promoted as Clang promotes them.
verified unsigned levels(Level x, Level y)
    ensures ((x < y && result == 1u) || (!(x < y) && result == 0u))
{
    if ((x <=> y) < 0) {
        return 1u;
    }
    return 0u;
}

verified bool shades(Shade x, Shade y)
    ensures (result == (x == y))
{
    return (x <=> y) == 0;
}

verified bool named_lt(int a, int b)
    ensures (result == (a < b))
{
    return std::is_lt(a <=> b);
}

verified bool named_lteq(int a, int b)
    ensures (result == (a <= b))
{
    return std::is_lteq(a <=> b);
}

verified bool named_gt(int a, int b)
    ensures (result == (a > b))
{
    return std::is_gt(a <=> b);
}

verified bool named_gteq(int a, int b)
    ensures (result == (a >= b))
{
    return std::is_gteq(a <=> b);
}

verified bool named_eq(int a, int b)
    ensures (result == (a == b))
{
    return std::is_eq(a <=> b);
}

verified bool named_neq(int a, int b)
    ensures (result == (a != b))
{
    return std::is_neq(a <=> b);
}

// A clause may state a three-way comparison too.
verified unsigned larger(unsigned a, unsigned b)
    ensures ((result <=> a) >= 0 && (result <=> b) >= 0)
{
    if (a < b) {
        return b;
    }
    return a;
}

int main() {
    std::printf("%u %u %u %d %d %d %d %d %d %d %u %d %d%d%d%d%d%d %d%d%d%d%d%d %u\n", order(1u, 2u), order(2u, 2u),
                order(3u, 2u), not_equal(1, 2) ? 1 : 0, at_most(2, 2) ? 1 : 0, at_least(1, 2) ? 1 : 0,
                zero_first(3, 2) ? 1 : 0, zero_first_equal(4, 4) ? 1 : 0, widened(-1, -2L) ? 1 : 0,
                flags(false, true) ? 1 : 0, levels(Level::low, Level::high), shades(dark, light) ? 1 : 0,
                named_lt(1, 2) ? 1 : 0, named_lteq(1, 2) ? 1 : 0, named_gt(1, 2) ? 1 : 0, named_gteq(1, 2) ? 1 : 0,
                named_eq(1, 2) ? 1 : 0, named_neq(1, 2) ? 1 : 0, named_lt(2, 2) ? 1 : 0, named_lteq(2, 2) ? 1 : 0,
                named_gt(2, 2) ? 1 : 0, named_gteq(2, 2) ? 1 : 0, named_eq(2, 2) ? 1 : 0, named_neq(2, 2) ? 1 : 0,
                larger(3u, 9u));
    return 0;
}
