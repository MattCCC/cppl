// SPEC: PROOF-001, PROOF-004, PROOF-011
// Written proofs, right ones and ones with one wrong step.

pure unsigned identity(unsigned x) {
    return x;
}

pure unsigned next(unsigned x) {
    return x + 1u;
}

proof true_by_reflexivity(unsigned x)
    proves (identity(x) == x)
{
    refl;
}

proof false_by_reflexivity(unsigned x)
    proves (next(x) == x)
{
    refl;
}

proof true_from_a_premise(unsigned x, unsigned y)
    proves (x == y ==> identity(x) == identity(y))
{
    assume same : x == y;
    rewrite same;
    refl;
}

proof false_from_the_wrong_premise(unsigned x, unsigned y)
    proves (x == y ==> next(x) == y)
{
    assume same : x == y;
    rewrite same;
    refl;
}

proof true_transitive(unsigned x, unsigned y, unsigned z)
    proves (x == y ==> y == z ==> x == z)
{
    assume first : x == y;
    assume second : y == z;
    rewrite first;
    exact second;
}

proof false_premise_of_another_shape(unsigned x, unsigned y)
    proves (x == y ==> y == x)
{
    assume wrong : y == x;
    exact wrong;
}

proof false_uses_what_nobody_assumed(unsigned x)
    proves (x == 0u)
{
    assume zero : x == 0u;
    exact zero;
}

proof true_from_nothing(unsigned x)
    proves (0u == 1u ==> x == 9u)
{
    assume impossible : 0u == 1u;
    contradiction impossible;
}

proof false_from_something_possible(unsigned x)
    proves (x == 1u ==> x == 9u)
{
    assume possible : x == 1u;
    contradiction possible;
}

law true_swapped(unsigned a, unsigned b)
    expects (a == b)
    proves (b == a);

proof symmetric(unsigned a, unsigned b)
    proves (true_swapped(a, b))
{
    assume same : a == b;
    rewrite same;
    refl;
}

proof true_named_step(unsigned x)
    proves (identity(identity(x)) == x)
{
    let step : identity(x) == x = {
        refl;
    }
    rewrite step;
    exact step;
}

proof false_named_step(unsigned x)
    proves (identity(x) == next(x))
{
    let step : identity(x) == next(x) = {
        refl;
    }
    exact step;
}
