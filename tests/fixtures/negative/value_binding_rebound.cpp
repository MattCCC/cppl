// A value binding introduces a new name: neither a proof binding nor another
// value binding of the block may take it again (SPEC.md PROOF-017, PROOF-019).
// Accepted twin: fixtures/value_bindings.cpp.

law doubled(@N n)
    proves (n + n == 2 * n);

proof value_then_proof(@N n)
    proves (doubled(n))
{
    let twice : @N = 2 * n;
    let twice : n + n == 2 * n = doubled(n);
    exact twice;
}

proof proof_then_value(@N n)
    proves (doubled(n))
{
    let same : n + n == 2 * n = doubled(n);
    let same : @N = n;
    exact doubled(n);
}

int main() {
    return 0;
}
