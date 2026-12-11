// SPEC: CONSTRUCT-112
// Refused: C++ leaves the call that writes 'pair.first' indeterminately
// sequenced with the read of 'c', the same member, so the sum may be either
// value; an expression naming a binding calls nothing that may write.
// The accepted counterpart is fixtures/structured_bindings.cpp.

struct Pair {
    unsigned first;
    unsigned second;
};

verified unsigned bump(Pair& pair)
    expects (pair.first < 100u)
    ensures (result == 0u)
{
    pair.first = pair.first + 1u;
    return 0u;
}

verified unsigned sum(unsigned x)
    expects (x < 50u)
    ensures (result == x)
{
    Pair pair{x, x};
    auto& [c, d] = pair;
    return bump(pair) + c;
}

int main() {
    return 0;
}
