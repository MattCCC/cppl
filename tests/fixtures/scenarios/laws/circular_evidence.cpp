// SPEC: PROOF-001
// REFUSED: itself
// Evidence may not rest on itself, directly or through another proof, whatever
// it claims.

pure unsigned identity(unsigned x) {
    return x;
}

law first_claim(unsigned x)
    proves (identity(x) == 7u);

law second_claim(unsigned x)
    proves (identity(x) == 7u);

proof first_by_second(unsigned x)
    proves (first_claim(x))
{
    exact second_by_first(x);
}

proof second_by_first(unsigned x)
    proves (second_claim(x))
{
    exact first_by_second(x);
}
