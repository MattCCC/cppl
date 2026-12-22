// A binding that writes a proposition is proven by evidence or by a body, never by a value
// (SPEC.md PROOF-017). Accepted twin: fixtures/proof_bindings.cpp.

pure unsigned identity(unsigned x) {
    return x;
}

law kept(unsigned x)
    proves (identity(x) == x)
{
    let e : identity(x) == x = x + 0u;
    exact e;
}

int main() {
    return 0;
}
