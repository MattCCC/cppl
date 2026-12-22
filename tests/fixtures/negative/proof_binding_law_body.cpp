// A Law whose proof is its own body states its conclusion under its premise, as any Law does: its
// conclusion is bound only where the premise is established, its whole statement keeps the premise,
// and it takes no more arguments than it has parameters (SPEC.md PROOF-016, PROOF-018).
// Accepted twin: fixtures/proof_bindings.cpp.

law bounded(unsigned x)
    expects (x < 10u)
    proves (x + 1u <= 10u);

law step(unsigned x)
    expects (x < 10u)
    proves (x + 1u <= 10u)
{
    exact bounded(x);
}

proof conclusion_alone(unsigned x)
    proves (x + 1u <= 10u)
{
    let s = step(x);
    exact s;
}

proof premise_kept(unsigned x)
    proves (x + 1u <= 10u)
{
    let every = step;
    exact every(x);
}

proof one_too_many(unsigned x)
    proves (x < 5u ==> x + 1u <= 10u)
{
    assume small : x < 5u;
    let s = step(x, x);
    exact s;
}

int main() {
    return 0;
}
