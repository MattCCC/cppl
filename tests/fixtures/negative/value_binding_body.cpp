// A value binding names a term; a body proves a proposition
// (SPEC.md PROOF-019). Accepted twin: fixtures/value_bindings.cpp.

law doubled(@N n)
    proves (n + n == 2 * n);

proof doubled_again(@N n)
    proves (doubled(n))
{
    let twice : @N = {
        refl;
    }
    exact doubled(n);
}

int main() {
    return 0;
}
