// `apply` instantiates the conclusion of its evidence to the goal (SPEC.md
// 15.6.3): the arguments left out are read off the goal, a quantifier's own
// binder among them, and the premises stated at them are what is left to prove.

#include <cstdio>

pure unsigned identity(unsigned x) {
    return x;
}

pure unsigned add(unsigned a, unsigned b) {
    return a + b;
}

proof returns_input(unsigned x)
    proves (Eq<unsigned>(identity(x), x))
{
    refl;
}

proof at_41()
    proves (identity(41u) == 42u)
{
    apply returns_input;
}

proof at_a_sum(unsigned a, unsigned b)
    proves (identity(add(a, b)) == add(a, b))
{
    apply returns_input;
}

proof both(unsigned a, unsigned b)
    proves (add(identity(a), identity(b)) == add(a, b))
{
    refl;
}

// Arguments are left out from the last.
proof at_seven_and(unsigned z)
    proves (add(identity(7u), identity(z)) == add(7u, z))
{
    apply both(7u);
}

proof zero_kept(unsigned x)
    proves (x == 0u ==> identity(x) == 0u)
{
    assume h : x == 0u;
    rewrite h;
    refl;
}

proof zero_kept_of_a_sum(unsigned y)
    proves (y + 1u == 0u ==> identity(y + 1u) == 0u)
{
    assume h : y + 1u == 0u;
    apply zero_kept;
    exact h;
}

// No statement can name `i`, and the goal decides the argument all the same.
proof zero_kept_everywhere(unsigned n)
    proves (forall (unsigned i) { i == 0u ==> identity(i) == 0u })
{
    apply zero_kept;
}

proof quantified_premise(unsigned n)
    proves ((forall (unsigned i) { i == 0u ==> identity(i) == n }) ==> identity(0u) == n)
{
    assume all : forall (unsigned i) { i == 0u ==> identity(i) == n };
    apply all;
    refl;
}

int main() {
    std::printf("%u %u\n", identity(3u), add(3u, 4u));
}
