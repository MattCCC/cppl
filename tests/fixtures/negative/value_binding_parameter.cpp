// A value binding cannot take the name of a parameter of its proof
// (SPEC.md PROOF-017). Accepted twin: fixtures/value_bindings.cpp.

law doubled(@N n)
    proves (n + n == 2 * n);

proof doubled_again(@N n)
    proves (doubled(n))
{
    let n : @N = 2;
    exact doubled(n);
}

int main() {
    return 0;
}
