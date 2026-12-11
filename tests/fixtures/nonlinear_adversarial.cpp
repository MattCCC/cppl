// Products of bounded unknowns, attacked from the accepted side (SPEC.md
// ARITH-003, ARITH-006; KERNEL.md 12). The true and defined counterpart of each
// claim in `negative/nonlinear_adv_*.cpp`: products of mixed-sign ranges at
// their exact McCormick corners, of `signed char` by `unsigned char` and of
// `short` by itself after promotion, of `int` widened to `long long` before it
// multiplies, of three unsigned factors whose product stays below 2^32, of
// factors a refinement bounds, an order a common factor keeps where nothing
// wraps, an enumeration holding every value of its fixed type, and a bound an
// invariant carries across iterations. Each is proven with nothing
// unresolved, and the program checks each claim against what it computes.
// `tests/e2e/nonlinear_adversarial.sh` drives it.
#include <cstdio>

type Thousand = unsigned where (self <= 1000u);

enum Wide : unsigned short { w0, w1 };

verified long long signed_bounds(int a, int b)
    expects (a >= -1000 && a <= 1000 && b >= -1000 && b <= 1000)
    ensures (result >= -1000000 && result <= 1000000)
{
    return a * b;
}

verified int corners(int a, int b)
    expects (a >= -5 && a <= 3 && b >= -7 && b <= 2)
    ensures (result >= -21 && result <= 35)
{
    return a * b;
}

verified int small_mixed(signed char a, unsigned char b)
    ensures (result >= -32640 && result <= 32385)
{
    return a * b;
}

verified int short_square(short a)
    ensures (result >= 0 && result <= 1073741824)
{
    return a * a;
}

// Defined for every pair of `int` values: the kernel decides it from the type
// each factor was widened from.
verified long long widened(int a, int b)
    ensures (true)
{
    return static_cast<long long>(a) * static_cast<long long>(b);
}

verified unsigned triple(unsigned a, unsigned b, unsigned c)
    expects (a >= 1u && b >= 1u && c >= 1u && a <= 1625u && b <= 1625u && c <= 1625u)
    ensures (result >= a)
{
    return a * b * c;
}

verified unsigned small_product(Thousand a, Thousand b)
    ensures (result <= 1000000u)
{
    return a * b;
}

verified bool kept_order(unsigned a, unsigned b, unsigned c)
    expects (a <= b && b <= 2147483647u && c <= 2u)
    ensures (result)
{
    return a * c <= b * c;
}

verified unsigned enum_wide(Wide a)
    ensures (result <= 65535u)
{
    return static_cast<unsigned>(a);
}

verified unsigned looped(unsigned n)
    expects (n <= 100u)
    ensures (result <= 10000u)
{
    unsigned i = 0u;
    unsigned last = 0u;
    while (i < n)
        invariant (i <= n && last <= 10000u)
        decreases (n - i)
    {
        i = i + 1u;
        last = i * i;
    }
    return last;
}

unsigned failures = 0u;
unsigned long long digest = 0u;

void check(const char* name, long long input, long long value, bool holds) {
    digest = digest * 1000003u + static_cast<unsigned long long>(value);
    if (!holds) {
        std::printf("%s(%lld) returned %lld, against its contract\n", name, input, value);
        ++failures;
    }
}

int main() {
    const int signs[] = {-1000, -7, -5, -1, 0, 1, 2, 3, 1000};
    for (const int a : signs) {
        for (const int b : signs) {
            const long long bounded = signed_bounds(a, b);
            check("signed_bounds", a, bounded, bounded >= -1000000 && bounded <= 1000000);
            if (a >= -5 && a <= 3 && b >= -7 && b <= 2) {
                const int corner = corners(a, b);
                check("corners", a, corner, corner >= -21 && corner <= 35);
            }
            const long long wide = widened(a * 2147483, b * 2147483);
            check("widened", a, wide, wide <= 4611686018427387904LL);
        }
    }
    check("widened", 0, widened(-2147483647 - 1, -2147483647 - 1),
          widened(-2147483647 - 1, -2147483647 - 1) <= 4611686018427387904LL);
    for (int a = -128; a <= 127; a += 17) {
        const int product = small_mixed(static_cast<signed char>(a), 255u);
        check("small_mixed", a, product, product >= -32640 && product <= 32385);
    }
    check("small_mixed", -128, small_mixed(-128, 255u), small_mixed(-128, 255u) == -32640);
    check("short_square", -32768, short_square(-32768), short_square(-32768) == 1073741824);
    check("triple", 1625, triple(1625u, 1625u, 1625u), triple(1625u, 1625u, 1625u) >= 1625u);
    check("small_product", 1000, small_product(1000u, 1000u), small_product(1000u, 1000u) == 1000000u);
    check("kept_order", 2147483647, kept_order(1u, 2147483647u, 2u) ? 1 : 0, kept_order(1u, 2147483647u, 2u));
    check("enum_wide", 65535, enum_wide(static_cast<Wide>(65535)), enum_wide(static_cast<Wide>(65535)) == 65535u);
    for (unsigned n = 0u; n <= 100u; n += 25u) {
        check("looped", n, looped(n), looped(n) <= 10000u);
    }
    std::printf("%u failures, digest %llu\n", failures, digest);
    return failures == 0u ? 0 : 1;
}
