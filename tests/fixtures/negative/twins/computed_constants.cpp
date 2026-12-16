// SPEC: ARITH-006, EDGECASE-043
// The twin of computed_constants.cpp: an initializer that overflows, which Clang
// folds to the least `int`, read by a function whose claim would hold of the
// folded value.

const int kOver = 2147483647 + 1;

verified int over()
    ensures (result < 0)
{
    return kOver;
}

int main() {
    return over() < 0 ? 0 : 1;
}
