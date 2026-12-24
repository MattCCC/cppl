// SPEC: DECLCOVER-021, EXPR-022
//
// A function defined in the region is the variant of the one of its name.
verified unsigned one()
    ensures (result == 1u)
{
    return 1u;
}

#pragma omp begin declare variant match(implementation = {vendor(llvm)})
unsigned one() {
    return 2u;
}
#pragma omp end declare variant

verified unsigned two()
    ensures (result == 2u)
{
    return one() + 1u;
}

int main() {
    return two() == 2u ? 0 : 1;
}
