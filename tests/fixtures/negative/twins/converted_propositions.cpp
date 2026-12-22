// Evidence used through definitional conversion of the whole proposition
// (SPEC.md 7.1, 15.6.2, 15.6.4, 15.6.7): what a `pure` function computes is
// unfolded inside an implication, a conjunction, a disjunction and beneath a
// quantifier, as it is in an equality that stands alone.

#include <cstdio>

pure unsigned identity(unsigned x) {
    return x;
}

pure unsigned after(unsigned x) {
    return x + 1u;
}

proof kept(unsigned x, unsigned y)
    proves (x < y ==> Eq<unsigned>(x, x) && x + 1u == x + 1u)
{
    assume h : x < y;
    refl;
}

proof kept_through_functions(unsigned x, unsigned y)
    proves (identity(x) < y ==> Eq<unsigned>(identity(x), x) && after(x) == x + 2u)
{
    exact kept(x, y);
}

proof everywhere(unsigned x)
    proves (forall (unsigned y) { Eq<unsigned>(y, y) && x == x })
{
    refl;
}

proof everywhere_through_functions(unsigned x)
    proves (forall (unsigned y) { Eq<unsigned>(identity(y), y) && identity(x) == x })
{
    exact everywhere(x);
}

proof chosen(unsigned x)
    proves (x == 1u || x == 2u ==> identity(x) == 1u || identity(x) == 2u)
{
    assume h : identity(x) == 1u || x == 2u;
    exact h;
}

// The premise is named as the goal supposes it or as what it converts to.
proof premise_unfolded(unsigned x)
    proves (Eq<unsigned>(identity(x), 3u) ==> Eq<unsigned>(after(x), 4u))
{
    assume h : Eq<unsigned>(x, 3u);
    rewrite h;
    refl;
}

proof bound_by_let(unsigned x, unsigned y)
    proves (x < y ==> Eq<unsigned>(identity(x), x) && after(x) == x + 1u)
{
    let all : identity(x) < y ==> Eq<unsigned>(x, x) && after(x) == x + 1u = kept(x, y);
    exact all;
}

int main() {
    std::printf("%u %u\n", identity(3u), after(3u));
}
