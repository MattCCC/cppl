// The conclusion of a Law is bound only where its premise is established (SPEC.md PROOF-016, PROOF-018).
// Accepted twin: fixtures/proof_bindings.cpp.

law step(unsigned x)
    expects (x < 10u)
    proves (x + 1u <= 10u);

proof unstepped(unsigned x)
    proves (x + 1u <= 10u)
{
    let s = step(x);
    exact s;
}

int main() {
    return 0;
}
