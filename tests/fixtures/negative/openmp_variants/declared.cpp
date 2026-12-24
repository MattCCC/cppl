// SPEC: DECLCOVER-021, EXPR-022
//
// OpenMP replaces the call of `one` by a call of `other`: the program computes 3.
unsigned other() {
    return 2u;
}

#pragma omp declare variant(other) match(implementation = {vendor(llvm)})
verified unsigned one()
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
