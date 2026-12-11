// SPEC: EXPR-002, EXPR-020
// Refused from C++17: `a[i] = i++` evaluates the increment before the left
// operand reads `i`, so the element written is the one after the element `i`
// first designated, which stays 0; claiming it holds `i` is false.
// The accepted counterpart is fixtures/nested_effects.cpp.

verified unsigned left_first(unsigned i)
    expects (i < 3u)
    ensures (result == i)
{
    unsigned a[4] = {0u, 0u, 0u, 0u};
    a[i] = i++;
    return a[i - 1u];
}

int main() {
    return 0;
}
