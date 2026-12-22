// The binding names what its evidence establishes at x + 1u, and the goal is about x:
// an inferred proposition is never adapted to the place it is used (SPEC.md PROOF-018).
// Accepted twin: fixtures/proof_bindings.cpp.

pure unsigned identity(unsigned x) {
    return x;
}

trusted law identity_fixed(unsigned x)
    proves (identity(x) == x);

law shifted(unsigned x)
    proves (identity(x) == x)
{
    let e = identity_fixed(x + 1u);
    exact e;
}

int main() {
    return 0;
}
