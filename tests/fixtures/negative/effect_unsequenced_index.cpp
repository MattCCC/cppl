// SPEC: EXPR-002, EXPR-020
// Refused in C++14: `a[i] = i++`: C++17 sequences the increment before the
// read of `i` on the left, and C++14 does not, so there it is undefined. In
// C++17 the contract is false: `i` is returned incremented.
// The accepted counterpart is fixtures/nested_effects.cpp.

verified unsigned index_beside(unsigned i)
    expects (i < 3u)
    ensures (result == i)
{
    unsigned a[4] = {0u, 0u, 0u, 0u};
    a[i] = i++;
    return i;
}

int main() {
    return 0;
}
