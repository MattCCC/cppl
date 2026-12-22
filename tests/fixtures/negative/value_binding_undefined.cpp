// Where a statement reads a value binding, its value owes its definedness
// there (SPEC.md PROOF-016, PROOF-019): the premise that makes it defined is
// assumed only after the binding that reads it. Accepted twin:
// fixtures/value_bindings.cpp.

proof unguarded_quotient(@Z a, @Z b)
    proves (b != 0 ==> a / b == a / b)
{
    let q : @Z = a / b;
    let same : q == a / b = {
        refl;
    }
    assume nonzero : b != 0;
    exact same;
}

int main() {
    return 0;
}
