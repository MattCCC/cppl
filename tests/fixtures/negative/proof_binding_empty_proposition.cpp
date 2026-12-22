// A `let` with a `:` writes an annotation after it (SPEC.md PROOF-017).
// Accepted twin: fixtures/proof_bindings.cpp.

pure unsigned identity(unsigned x) {
    return x;
}

trusted law identity_fixed(unsigned x)
    proves (identity(x) == x);

law empty(unsigned x)
    proves (identity(x) == x)
{
    let e : = identity_fixed(x);
    exact e;
}

int main() {
    return 0;
}
