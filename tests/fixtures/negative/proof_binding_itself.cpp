// A binding is in scope only after its statement, so its evidence cannot name it (SPEC.md PROOF-015).
// Accepted twin: fixtures/proof_bindings.cpp.

pure unsigned identity(unsigned x) {
    return x;
}

law itself(unsigned x)
    proves (identity(x) == x)
{
    let e = e(x);
    exact e;
}

int main() {
    return 0;
}
