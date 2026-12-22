// A name binds one proposition wherever it is in scope (SPEC.md PROOF-017).
// Accepted twin: fixtures/proof_bindings.cpp.

pure unsigned identity(unsigned x) {
    return x;
}

trusted law identity_fixed(unsigned x)
    proves (identity(x) == x);

law twice(unsigned x)
    proves (identity(identity(x)) == x)
{
    let e = identity_fixed(x);
    let e = identity_fixed(identity(x));
    rewrite e;
    refl;
}

int main() {
    return 0;
}
