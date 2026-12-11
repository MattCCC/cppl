// SPEC: EXPR-002, EXPR-020
// Refused from C++17: `x = x++` assigns the value `x++` yields, the value
// before the increment, after the increment is done, so `x` is unchanged and
// claiming it one more is false.
// The accepted counterpart is fixtures/nested_effects.cpp.

verified unsigned incremented_self(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    x = x++;
    return x;
}

int main() {
    return 0;
}
