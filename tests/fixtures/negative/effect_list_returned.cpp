// SPEC: EXPR-002, EXPR-020
// Refused: `return Pair{x, x++}` reads `x` for the first element before the
// second's increment, so `result.a` is `x`. Built from its elements where the
// list stands, the object would read `x` after the increment and prove this
// false claim; each member is bound to the element read where it was read.
// The accepted counterpart is fixtures/nested_effects.cpp.

struct Pair {
    unsigned a;
    unsigned b;
};

verified Pair made(unsigned x)
    expects (x < 100u)
    ensures (result.a == x + 1u && result.b == x)
{
    return Pair{x, x++};
}

int main() {
    return 0;
}
