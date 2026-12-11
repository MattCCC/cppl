// SPEC: EXPR-002
// Refused: `x++ + x` inside one element of a braced list: the read of `x` is
// unsequenced with the increment, which is undefined behavior. A list orders
// its elements, not what one element holds.
// The accepted counterpart is fixtures/nested_effects.cpp.

struct Pair {
    unsigned a;
    unsigned b;
};

verified unsigned within(unsigned x)
    expects (x < 100u)
    ensures (result == x + x + 1u)
{
    Pair p{x++ + x, 0u};
    return p.a + p.b;
}

int main() {
    return 0;
}
