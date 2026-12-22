// Evidence is instantiated at no more arguments than it quantifies over (SPEC.md PROOF-018).
// Accepted twin: fixtures/proof_bindings.cpp.

pure unsigned identity(unsigned x) {
    return x;
}

trusted law identity_fixed(unsigned x)
    proves (identity(x) == x);

law extra(unsigned x)
    proves (identity(x) == x)
{
    let e = identity_fixed(x, x);
    exact e;
}

int main() {
    return 0;
}
