// SPEC: CONSTRUCT-112
// Refused: a reference decomposition names the members of its initializer,
// so a write through a name writes the original; the claim that the
// original keeps its value is false.
// The accepted counterpart is fixtures/structured_bindings.cpp.

struct Pair {
    unsigned first;
    unsigned second;
};

verified unsigned alias_written(Pair pair)
    ensures (result == pair.first)
{
    auto& [c, d] = pair;
    c = 7u;
    return pair.first;
}

int main() {
    return 0;
}
