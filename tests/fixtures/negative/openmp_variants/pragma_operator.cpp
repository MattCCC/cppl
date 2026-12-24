// SPEC: DECLCOVER-021, EXPR-022
//
// The operator writes the directive where a macro cannot write a `#`.
#define OPENMP(directive) _Pragma(#directive)

unsigned other() {
    return 2u;
}

OPENMP(omp declare variant(other) match(implementation = {vendor(llvm)}))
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
