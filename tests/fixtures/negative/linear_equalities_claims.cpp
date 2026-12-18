// One step past each claim of tests/fixtures/linear_equalities.cpp (SPEC.md
// EQ-010, CASE-015). The equalities fix `a` as 4 times `d`, not one more, and
// a path that two of them hold on leaves `a` free. Each claim is refused at its
// function with an assignment that falsifies it, by
// tests/negative/linear_equalities.sh.

verified unsigned scaled_past(unsigned a, unsigned b, unsigned c, unsigned d)
    expects (a <= 1000u && b <= 1000u && c <= 1000u && d <= 1000u && a + c == 2u * b + 3u * d && a + b == c + d &&
            2u * a + 3u * d == b + c)
    ensures (result == 4u * d + 1u)
{
    return a;
}

verified int signed_scaled_past(int a, int b, int c, int d)
    expects (a >= 0 && a <= 1000 && b >= 0 && b <= 1000 && c >= 0 && c <= 1000 && d >= 0 && d <= 1000 &&
            a + c == 2 * b + 3 * d && a + b == c + d && 2 * a + 3 * d == b + c)
    ensures (result == 4 * d + 1)
{
    return a;
}

verified unsigned checked_two(unsigned a, unsigned b, unsigned c, unsigned d)
    expects (a <= 1000u && b <= 1000u && c <= 1000u && d <= 1000u)
    ensures (result == 0u)
{
    if (a + c == 2u * b + 3u * d && a + b == c + d) {
        return 4u * d - a;
    }
    return 0u;
}

// SPEC: ARITH-003, EQ-002, EQ-009
verified unsigned even_multiplier(unsigned x, unsigned y)
    expects (1000002u * x == 1000002u * y)
    ensures (result == y)
{
    return x;
}

verified unsigned long long wrong_offset(unsigned long long x, unsigned long long y)
    expects (1000003ull * x + 47ull == 1000003ull * y + 48ull)
    ensures (result == y)
{
    return x;
}

verified unsigned no_carry_guard(unsigned x, unsigned y)
    ensures (result >= x)
{
    return x + y;
}

verified unsigned no_borrow_guard(unsigned x, unsigned y)
    ensures (result <= x)
{
    return x - y;
}

// SPEC: EQ-009, ARITH-003. The high bit is lost for the even factor.
verified unsigned upper_edge_included(unsigned x, unsigned y, unsigned end)
    expects (x <= 2147483648u && y <= 2147483647u && 2000006u * x == 2000006u * y && y < end)
    ensures (result <= end)
{
    return x + 1u;
}

verified bool promoted_as_byte(signed char x, unsigned char y)
    ensures (result == (static_cast<unsigned char>(x) < y))
{
    return x < y;
}

int main() {
    return 0;
}
