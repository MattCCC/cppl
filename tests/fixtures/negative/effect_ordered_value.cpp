// SPEC: EXPR-002, EXPR-020
// Refused from C++17: `a[i++] = i` evaluates its right operand and then its
// left, increment included, so `i` is one more after it; claiming it unchanged
// is false.
// The accepted counterpart is fixtures/nested_effects.cpp.

verified unsigned value_after(unsigned i)
    expects (i < 3u)
    ensures (result == i)
{
    unsigned a[4] = {9u, 9u, 9u, 9u};
    a[i++] = i;
    return i;
}

int main() {
    return 0;
}
