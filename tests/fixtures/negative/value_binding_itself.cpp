// A value binding is not in scope in its own value (SPEC.md PROOF-019).
// Accepted twin: fixtures/value_bindings.cpp.

law doubled(@N n)
    proves (n + n == 2 * n);

proof doubled_again(@N n)
    proves (doubled(n))
{
    let twice : @N = twice + n;
    exact doubled(n);
}

int main() {
    return 0;
}
