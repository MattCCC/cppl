// A Law applied inside a proposition states the Law's own proposition at the
// arguments (SPEC.md LAW-003, PROOF-009): under a connective, beneath a
// quantifier, in a later Law and in a proof statement.

#include <cstdio>

pure unsigned identity(unsigned x) {
    return x;
}

law kept(unsigned x)
    expects (x == 0u)
    proves (identity(x) == 0u);

law whole(unsigned x)
    proves (kept(x));

law pair(unsigned x, unsigned y)
    proves (kept(x) && kept(y));

law under_a_premise(unsigned x, unsigned y)
    proves (y == 1u ==> kept(x));

law everywhere(unsigned n)
    proves (forall (unsigned i) { kept(i) });

proof opened(unsigned x, unsigned y)
    proves (y == 1u ==> kept(x))
{
    assume first : y == 1u;
    assume h : x == 0u;
    rewrite h;
    refl;
}

proof supposed(unsigned x)
    proves (kept(x) ==> kept(identity(x)))
{
    assume h : kept(x);
    exact h;
}

proof negated(unsigned x)
    proves (!kept(x) ==> !kept(x))
{
    assume h : !kept(x);
    exact h;
}

proof stated_again(unsigned x, unsigned y)
    proves (y == 1u ==> kept(x))
{
    assume first : y == 1u;
    let again : kept(x) = {
        assume h : x == 0u;
        rewrite h;
        refl;
    }
    exact again;
}

int main() {
    std::printf("%u\n", identity(5u));
}
