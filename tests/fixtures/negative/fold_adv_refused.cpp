// SPEC: TEMPLATE-001, TEMPLATE-004, EXPR-015, EXPR-022
// Folds over a pack, attacked (SPEC.md TEMPLATE-001, TEMPLATE-004; EXPR-015,
// EXPR-022). Each specialization is verified with its pack expanded: an
// unsigned sum claimed never below its first element though it wraps, a fold
// of an `int` and an `unsigned` below 50 claimed below 100 though a negative
// `int` converts to a large `unsigned`, an empty `&&` fold claimed false, an `&&` fold dividing
// by each element though only an earlier false element would stop it, a
// signed product of two elements each below 100001 and a shift fold whose
// counts may reach the width. Each claim and each operation is refused at
// the specialization main makes. The counterparts, with bounds that hold and
// claims that are true, are in `fold_adversarial.cpp`.
#include <cstdio>

template <typename... Values>
verified unsigned wrapped_sum(unsigned first, Values... values)
    ensures (result >= first)
{
    return (first + ... + values);
}

template <typename... Rest>
verified unsigned mixed(int head, Rest... rest)
    expects (((rest < 50u) && ...))
    ensures (result < 100u)
{
    return (head + ... + rest);
}

template <typename... Values>
verified bool empty_and(Values... values)
    ensures (!result)
{
    return ((values > 0u) && ...);
}

template <typename... Values>
verified bool divided(Values... values)
    ensures (true)
{
    return ((100u / values > 1u) && ...);
}

template <typename... Values>
verified int product(Values... values)
    expects (((values >= 0 && values <= 100000) && ...))
    ensures (true)
{
    return (values * ...);
}

template <typename... Counts>
verified unsigned shifted(unsigned base, Counts... counts)
    expects (((counts < 40u) && ...))
    ensures (true)
{
    return (base << ... << counts);
}

int main() {
    std::printf("%u %u %d %d %d %u\n", wrapped_sum(4294967295u, 2u), mixed(-5, 3u), empty_and() ? 1 : 0,
                divided(1u, 0u) ? 1 : 0, product(100000, 100000), shifted(1u, 2u, 35u));
    return 0;
}
