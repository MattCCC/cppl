// A body proves a written proposition only: `let h = { ... }` states none (SPEC.md PROOF-017).
// Accepted twin: fixtures/proof_bindings.cpp.

pure unsigned identity(unsigned x) {
    return x;
}

law identity_everywhere(unsigned x)
    proves (identity(x) == x)
{
    let every = {
        refl;
    }
    exact every(x);
}

int main() {
    return 0;
}
