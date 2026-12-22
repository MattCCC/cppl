// `const` keeps its C++ meaning: `const proof h = e;` begins no proof statement (SPEC.md PROOF-017).
// Accepted twin: fixtures/proof_bindings.cpp.

pure unsigned identity(unsigned x) {
    return x;
}

trusted law identity_fixed(unsigned x)
    proves (identity(x) == x);

law constant(unsigned x)
    proves (identity(x) == x)
{
    const proof e = identity_fixed(x);
    exact e;
}

int main() {
    return 0;
}
