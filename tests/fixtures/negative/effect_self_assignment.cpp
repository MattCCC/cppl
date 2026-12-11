// SPEC: EXPR-002, EXPR-020
// Refused in C++14: `x = x++`: two writes of `x` in one full-expression,
// which C++17 sequences and C++14 does not. In C++17 the contract is false:
// `x` is left as it was.
// The accepted counterpart is fixtures/nested_effects.cpp.

verified unsigned self_assigned(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    x = x++;
    return x;
}

int main() {
    return 0;
}
