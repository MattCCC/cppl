// SPEC: CONSTRUCT-112
// Refused: a by-value decomposition copies its initializer, so a write
// through a name changes the copy and never the original; the claim that it
// reaches the original is false.
// The accepted counterpart is fixtures/structured_bindings.cpp.

struct Pair {
    unsigned first;
    unsigned second;
};

verified unsigned copy_kept(Pair pair)
    ensures (result == 7u)
{
    auto [a, b] = pair;
    a = 7u;
    return pair.first;
}

int main() {
    return 0;
}
