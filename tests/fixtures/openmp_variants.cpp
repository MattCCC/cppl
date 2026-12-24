// SPEC: DECLCOVER-021, EXPR-022
//
// Without OpenMP the directive is ignored, and with it a directive that
// declares no variant leaves every call as it is written.
unsigned other() {
    return 2u;
}

#ifndef WITHOUT_VARIANT
#pragma omp declare variant(other) match(implementation = {vendor(llvm)})
#endif
verified unsigned one()
    ensures (result == 1u)
{
    return 1u;
}

#pragma omp declare simd
verified unsigned doubled(unsigned variant)
    expects (variant < 8u)
    ensures (result == variant + variant)
{
    return variant + variant;
}

verified unsigned three()
    ensures (result == 3u)
{
    return doubled(one()) + 1u;
}

int main() {
    return three() == 3u && other() == 2u ? 0 : 1;
}
