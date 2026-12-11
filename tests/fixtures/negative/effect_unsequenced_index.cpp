// SPEC: EXPR-002, EXPR-020
// Refused: `a[i] = i++`: C++17 sequences the increment before the read of `i`
// on the left, C++14 does not, and the two are refused in every mode rather
// than verified by the mode.
// The accepted counterpart is fixtures/nested_effects.cpp.

verified unsigned index_beside(unsigned i)
    expects (i < 3u)
    ensures (result == i + 1u)
{
    unsigned a[4] = {0u, 0u, 0u, 0u};
    a[i] = i++;
    return i;
}

int main() {
    return 0;
}
