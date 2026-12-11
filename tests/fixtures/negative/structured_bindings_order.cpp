// SPEC: CONSTRUCT-112
// Refused: the names bind the members in declaration order, so the second
// name is the second member; the claim that it is the first is false.
// The accepted counterpart is fixtures/structured_bindings.cpp.

struct Pair {
    unsigned first;
    unsigned second;
};

verified unsigned second_of(Pair pair)
    ensures (result == pair.first)
{
    auto [a, b] = pair;
    return b;
}

int main() {
    return 0;
}
