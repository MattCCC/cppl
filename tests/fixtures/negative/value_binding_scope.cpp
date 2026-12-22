// A value binding is not in scope after the body that binds it
// (SPEC.md PROOF-019). Accepted twin: fixtures/value_bindings.cpp.

law doubled(@N n)
    proves (n + n == 2 * n);

proof after_the_body(@N n)
    proves (doubled(n))
{
    let h : n + n == 2 * n = {
        let twice : @N = 2 * n;
        exact doubled(n);
    }
    let g : n + n == twice = h;
    exact g;
}

int main() {
    return 0;
}
