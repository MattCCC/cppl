// SPEC: CONSTRUCT-112
// Refused: C++ leaves the increment of 'pair.first' unsequenced with the
// read of 'c', the same member, which is undefined behavior; an expression
// naming a binding has no side effect inside it.
// The accepted counterpart is fixtures/structured_bindings.cpp.

struct Pair {
    unsigned first;
    unsigned second;
};

verified unsigned sum(unsigned x)
    ensures (result == x + x)
{
    Pair pair{x, x};
    auto& [c, d] = pair;
    unsigned v = pair.first++ + c;
    return v;
}

int main() {
    return 0;
}
