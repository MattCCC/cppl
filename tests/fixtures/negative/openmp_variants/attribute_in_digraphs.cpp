// SPEC: DECLCOVER-021, EXPR-022, SRCCOMPAT-001
//
// `<:` and `:>` are other spellings of the brackets of an attribute.
unsigned other() {
    return 2u;
}

<:<:using omp: directive(declare variant(other) match(implementation = {vendor(llvm)})):>:> verified unsigned one()
    ensures (result == 1u)
{
    return 1u;
}

verified unsigned two()
    ensures (result == 2u)
{
    return one() + 1u;
}

int main() {
    return two() == 2u ? 0 : 1;
}
