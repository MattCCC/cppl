// SPEC: EQ-002, EQ-003, EQ-005, EQ-007, PROOF-002, ARITH-001, ARITH-002.
// Every step may introduce a variable on either side. The product and
// increment in mix are both unsigned and may wrap before the remainder.
pure unsigned mix(unsigned a, unsigned b) {
    unsigned product = a * b;
    return product + 1u;
}
law product_mod(unsigned x, unsigned y, unsigned z)
    expects (x * y == z)
    proves ((z % 11u) == ((y * x) % 11u));
law opaque(unsigned x, unsigned y, unsigned z)
    expects (mix(x, y) == z)
    proves ((z % 11u) == ((y * x + 1u) % 11u));
law direct(unsigned x, unsigned y, unsigned z)
    expects (z == mix(x, y))
    proves ((z % 11u) == ((y * x + 1u) % 11u));
law combine(unsigned x, unsigned y, unsigned z, unsigned t)
    expects (mix(x, y) == z && t == (z % 11u))
    proves ((t % 7u) == (((y * x + 1u) % 11u) % 7u));
law independent(unsigned x, unsigned y, unsigned z, unsigned a, unsigned b, unsigned c)
    expects (mix(x, y) == z && mix(a, b) == c)
    proves ((z + 2u * c) == ((y * x + 1u) + 2u * (b * a + 1u)));
law chained(unsigned x, unsigned y, unsigned a, unsigned b, unsigned c)
    expects (mix(x, y) == a && mix(a, y) == b && mix(b, y) == c)
    proves ((c % 13u) == (mix(mix(mix(x, y), y), y) % 13u));
law nested(unsigned x, unsigned y, unsigned a, unsigned b, unsigned c)
    expects (mix(x, y) == a && mix(a, y) == b && mix(b, y) == c)
    proves ((c % 13u) == (((((y * x + 1u) * y + 1u) * y) + 1u) % 13u));
law same_definition(unsigned x, unsigned y, unsigned a, unsigned b)
    expects (mix(x, y) == a && (x * y + 1u) == b)
    proves ((a % 11u) == (b % 11u));
law backwards(unsigned x, unsigned y, unsigned a, unsigned b, unsigned c)
    expects (mix(x, y) == a && mix(a, y) == b && mix(b, y) == c)
    proves (c == ((y * x + 1u) * y + 1u) * y + 1u);
law alternating(unsigned x, unsigned y, unsigned a, unsigned b, unsigned c)
    expects (mix(x, y) == a && b == mix(a, y) && mix(b, y) == c)
    proves (c == ((y * x + 1u) * y + 1u) * y + 1u);
law wrapped(unsigned x, unsigned y, unsigned a, unsigned b, unsigned c)
    expects (mix(x, y) == a && b == mix(a, y) && mix(b, y) == c)
    proves (c % 71u == (((y * x + 1u) * y + 1u) * y + 1u) % 71u);
law bound(unsigned x, unsigned y, unsigned a, unsigned b, unsigned c)
    expects (mix(x, y) == a && b == mix(a, y) && mix(b, y) == c && ((y * x + 1u) * y + 1u) * y + 1u < 15u)
    proves (c < 16u);
law scoped(unsigned x, unsigned y, unsigned a, unsigned b, unsigned c)
    expects (mix(x, y) == a && mix(a, y) == b && mix(b, y) == c)
    proves (forall (unsigned t) { ((t + c) % 17u) == ((t + ((y * x + 1u) * y + 1u) * y + 1u) % 17u) });
verified unsigned through_calls(unsigned x, unsigned y, unsigned a, unsigned b, unsigned c)
    expects (mix(x, y) == a && b == mix(a, y) && mix(b, y) == c)
    ensures (result == (((y * x + 1u) * y + 1u) * y + 1u) % 71u)
{
    return c % 71u;
}
law wide(unsigned long long x, unsigned long long y, unsigned long long a, unsigned long long b, unsigned long long c)
    expects (x * y + 1ull == a && a * y + 1ull == b && b * y + 1ull == c)
    proves (c % 71ull == (((y * x + 1ull) * y + 1ull) * y + 1ull) % 71ull);
int main() {
    return through_calls(1u, 2u, 3u, 7u, 15u) == 15u && through_calls(~0u, 2u, ~0u, ~0u, ~0u) == (~0u % 71u) ? 0 : 1;
}
