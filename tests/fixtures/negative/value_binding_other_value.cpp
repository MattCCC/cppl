// A proposition about a value binding is about its value: one that does not
// hold of it is not proven (SPEC.md PROOF-019). Accepted twin:
// fixtures/value_bindings.cpp.

proof off_by_one(@Z a)
    proves (a + 1 == a + 1)
{
    let next : @Z = a + 1;
    let same : next == a = {
        refl;
    }
    refl;
}

int main() {
    return 0;
}
