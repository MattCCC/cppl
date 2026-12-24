// SPEC: DECLCOVER-021, EXPR-022
// FLAGS: -fopenmp-simd
// REFUSED: OpenMP may call another function than the one a call names
// OpenMP replaces the call of `one` by a call of its variant, so the program
// computes 3 and not 2.
unsigned other() {
    return 2u;
}

#pragma omp declare variant(other) match(implementation = {vendor(llvm)})
verified unsigned one()
    ensures (result == 1u)
{
    return 1u;
}

verified unsigned false_calls_the_variant()
    ensures (result == 2u)
{
    return one() + 1u;
}
