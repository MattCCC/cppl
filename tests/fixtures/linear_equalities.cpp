// Claims that follow from several equalities among the same unknowns (SPEC.md
// EQ-010, ARITH-002; KERNEL.md 13).
//
// Three equalities among four bounded unknowns fix `a`, `b` and `c` as 4, 4
// and 7 times `d`. A claim about them is proven by refuting its negation, and
// the search that finds the refutation eliminates one unknown at a time.
// Combining every row that bounds an unknown from above with every row that
// bounds it from below multiplies the rows at each step, and with these
// equalities that passes the search's bound on rows, leaving the claim
// unresolved. Each equality is therefore substituted for one of its unknowns
// first, which leaves no more rows than there were. The search is untrusted:
// the kernel checks the certificate it finds as it checks any other. Each
// function is the accepted twin of a claim in
// tests/fixtures/negative/linear_equalities_claims.cpp, refused by
// tests/negative/linear_equalities.sh. `main` runs every function and checks
// what it computes.

// SPEC: EQ-010
verified unsigned scaled(unsigned a, unsigned b, unsigned c, unsigned d)
    expects (a <= 1000u && b <= 1000u && c <= 1000u && d <= 1000u && a + c == 2u * b + 3u * d && a + b == c + d &&
             2u * a + 3u * d == b + c)
    ensures (result == 4u * d)
{
    return a;
}

// The same equalities over signed unknowns, each sum owing that it fits.
verified int signed_scaled(int a, int b, int c, int d)
    expects (a >= 0 && a <= 1000 && b >= 0 && b <= 1000 && c >= 0 && c <= 1000 && d >= 0 && d <= 1000 &&
             a + c == 2 * b + 3 * d && a + b == c + d && 2 * a + 3 * d == b + c)
    ensures (result == 4 * d)
{
    return a;
}

// Equalities the path establishes, not the caller: where all three hold,
// `4u * d - a` does not wrap.
verified unsigned checked(unsigned a, unsigned b, unsigned c, unsigned d)
    expects (a <= 1000u && b <= 1000u && c <= 1000u && d <= 1000u)
    ensures (result == 0u)
{
    if (a + c == 2u * b + 3u * d && a + b == c + d && 2u * a + 3u * d == b + c) {
        return 4u * d - a;
    }
    return 0u;
}

// SPEC: ARITH-003, EQ-002, EQ-009. These operations may wrap, and the
// multiplication can wrap many times even on a single input.
verified unsigned carry_add(unsigned x, unsigned y)
    expects (x <= 4294967295u - y)
    ensures (result >= x && result >= y)
{
    return x + y;
}

verified bool carry_test(unsigned x, unsigned y)
    ensures (result == (x > 4294967295u - y))
{
    return x + y < x;
}

verified bool borrow_test(unsigned x, unsigned y)
    ensures (result == (x < y))
{
    return x - y > x;
}

verified unsigned cancel_odd(unsigned x, unsigned y)
    expects (1000003u * x == 1000003u * y)
    ensures (result == y)
{
    return x;
}

verified bool product_same(unsigned x, unsigned y)
    ensures (result == (x == y))
{
    return 1000003u * x == 1000003u * y;
}

verified bool sum_same(unsigned x, unsigned y, unsigned z)
    ensures (result == (x == y))
{
    return x + z == y + z;
}

verified unsigned long long cancel_offset(unsigned long long x, unsigned long long y)
    expects (1000003ull * x + 47ull == 1000003ull * y + 47ull)
    ensures (result == y)
{
    return x;
}

// SPEC: EQ-009, ARITH-003, ARITH-008. The range excludes collisions
// after scaling by the remaining power of two.
verified unsigned next_below(unsigned x, unsigned y, unsigned end)
    expects (x <= 2147483647u && y <= 2147483647u && 2000006u * x == 2000006u * y && y < end)
    ensures (result <= end)
{
    return x + 1u;
}

verified bool equal_low_bits(unsigned x, unsigned y)
    ensures (result == (x % 2147483648u == y % 2147483648u))
{
    return 2000006u * x == 2000006u * y;
}

verified bool scaled_pair(unsigned long long x, unsigned long long y)
    expects (x < 4611686018427387904ull && y < 4611686018427387904ull)
    ensures (result == (x == y))
{
    return 4000012ull * x == 4000012ull * y;
}

// Both operands promote to int before comparison.
verified bool equal_promoted(signed char x, unsigned char y)
    ensures (result == (x <= y && x >= y))
{
    return x == y;
}

verified bool different_promoted(signed char x, unsigned char y)
    ensures (result == (x < y || x > y))
{
    return x != y;
}

int main() {
    if (scaled(4u, 4u, 7u, 1u) != 4u || scaled(40u, 40u, 70u, 10u) != 40u) {
        return 1;
    }
    if (signed_scaled(8, 8, 14, 2) != 8 || signed_scaled(0, 0, 0, 0) != 0) {
        return 2;
    }
    if (checked(4u, 4u, 7u, 1u) != 0u || checked(5u, 4u, 7u, 1u) != 0u) {
        return 3;
    }
    if (carry_add(4294967294u, 1u) != 4294967295u || !carry_test(4294967295u, 1u) || carry_test(4294967294u, 1u) ||
        !borrow_test(0, 1) || borrow_test(1, 1)) {
        return 4;
    }
    if (cancel_odd(~0u, ~0u) != ~0u || !product_same(~0u, ~0u) || product_same(0, 0x80000000u) ||
        !sum_same(1u, 1u, ~0u) || sum_same(0, 1, ~0u) || cancel_offset(~0ull, ~0ull) != ~0ull) {
        return 5;
    }
    if (next_below(2147483647u, 2147483647u, 2147483648u) != 2147483648u || !equal_low_bits(0, 2147483648u) ||
        equal_low_bits(1, 2147483648u) || !scaled_pair(4611686018427387903ull, 4611686018427387903ull) ||
        scaled_pair(0, 1)) {
        return 6;
    }
    for (int i = -128; i <= 127; ++i) {
        for (int j = 0; j <= 255; ++j) {
            const auto x = static_cast<signed char>(i);
            const auto y = static_cast<unsigned char>(j);
            if (equal_promoted(x, y) != (i == j) || different_promoted(x, y) != (i != j)) {
                return 7;
            }
        }
    }
    return 0;
}
