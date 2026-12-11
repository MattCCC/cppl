// Folds over a pack, attacked from the accepted side (SPEC.md TEMPLATE-001,
// TEMPLATE-004; EXPR-015, EXPR-022). The counterpart of each claim in
// `negative/fold_adv_refused.cpp`: an unsigned sum of bounded elements never
// below its first, a fold of a bounded nonnegative `int` and bounded
// `unsigned` elements below 100, an empty `&&` fold true, an `&&` fold
// dividing by elements each nonzero, a signed product of two elements each
// at most 1000 and a shift fold whose counts stay below the width. Each is
// proven with nothing unresolved at the specializations main makes, and the
// program checks each claim against what it computes.
// `tests/e2e/fold_adversarial.sh` drives it.
#include <cstdio>

template <typename... Values>
verified unsigned wrapped_sum(unsigned first, Values... values)
    expects (first <= 1000000u && ((values <= 1000000u) && ...))
    ensures (result >= first)
{
    return (first + ... + values);
}

template <typename... Rest>
verified unsigned mixed(int head, Rest... rest)
    expects (head >= 0 && head < 50 && ((rest < 50u) && ...))
    ensures (result < 100u)
{
    return (head + ... + rest);
}

template <typename... Values>
verified bool empty_and(Values... values)
    ensures (result)
{
    return ((values > 0u) && ...);
}

template <typename... Values>
verified bool divided(Values... values)
    expects (((values != 0u) && ...))
    ensures (true)
{
    return ((100u / values > 1u) && ...);
}

template <typename... Values>
verified int product(Values... values)
    expects (((values >= 0 && values <= 1000) && ...))
    ensures (true)
{
    return (values * ...);
}

template <typename... Counts>
verified unsigned shifted(unsigned base, Counts... counts)
    expects (((counts < 32u) && ...))
    ensures (true)
{
    return (base << ... << counts);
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
    for (unsigned v = 0u; v < 8u; ++v) {
        const unsigned big = v * 125000u;
        check("wrapped_sum", v, wrapped_sum(big, v, 1000000u), wrapped_sum(big, v, 1000000u) >= big);
        check("wrapped_sum", v, wrapped_sum(big), wrapped_sum(big) == big);
        const int head = static_cast<int>(v * 7u);
        check("mixed", v, mixed(head, 49u - v), mixed(head, 49u - v) < 100u);
        check("mixed", v, mixed(head), mixed(head) == v * 7u);
        check("empty_and", v, empty_and() ? 1 : 0, empty_and());
        check("divided", v, divided(v + 1u, 2u) ? 1 : 0, divided(v + 1u, 2u) == (100u / (v + 1u) > 1u));
        const int side = static_cast<int>(v * 125u);
        check("product", v, product(side, 1000), product(side, 1000) == side * 1000);
        check("shifted", v, shifted(1u, v, 31u - v), shifted(1u, v, 31u - v) == 2147483648u);
    }
    std::printf("%u failures, digest %llu\n", failures, digest);
    return failures == 0u ? 0 : 1;
}
