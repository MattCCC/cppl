// Negated formal propositions (SPEC.md 7.8, B.4, LOOP-009, GRAMMAR.md 25, 28,
// 29, 33): `!` negates a formal equality, a quantifier, an implication and any
// connective of them, in a law, a contract and a loop invariant.

#include <cstdio>

law distinct(unsigned x, unsigned y)
    expects (x < y)
    proves (!Eq<unsigned>(x, y));

law some_not_below(unsigned n)
    proves (!(forall (unsigned i) { i < n }));

law none_below(unsigned n)
    expects (n == 0u)
    proves (!(exists (unsigned i) { i < n }));

law neither(unsigned x)
    expects (x > 3u)
    proves (!(Eq<unsigned>(x, 0u) || x == 1u));

law not_both(unsigned x, unsigned y)
    expects (x < y)
    proves (!(Eq<unsigned>(x, 5u) && y == 5u));

law not_implied(unsigned x)
    expects (x == 2u)
    proves (!(x > 1u ==> x > 2u));

law strictly_below(unsigned x, unsigned y)
    expects (!Eq<unsigned>(x, y) && x <= y)
    proves (x < y);

proof supposed(unsigned x)
    proves (!(Eq<unsigned>(x, 1u) && x == 2u))
{
    assume h : Eq<unsigned>(x, 1u);
    rewrite h;
    refl;
}

// No value taken so far is the one this returns.
verified unsigned next_free(unsigned used)
    expects (used < 100u)
    ensures (!(exists (unsigned taken) { taken < used && taken == result }))
{
    return used;
}

verified unsigned apart(unsigned a, unsigned b)
    expects (!Eq<unsigned>(a, b))
    ensures (result > 0u)
{
    if (a < b) {
        return b - a;
    }
    return a - b;
}

verified unsigned step_apart(unsigned a)
    expects (a < 10u)
    ensures (result > 0u)
{
    return apart(a, a + 1u);
}

verified unsigned below_ten(unsigned n)
    expects (n < 10u)
    ensures (!Eq<unsigned>(result, 10u))
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n && !(Eq<unsigned>(i, 10u) || i > 10u))
        decreases (n - i)
    {
        i = i + 1u;
    }
    return i;
}

int main() {
    std::printf("%u %u %u\n", next_free(4u), step_apart(3u), below_ten(6u));
}
