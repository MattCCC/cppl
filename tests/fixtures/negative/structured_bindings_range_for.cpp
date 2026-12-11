// SPEC: CONSTRUCT-112
// Refused: a range-based for whose loop variable is a structured binding.
// The accepted counterpart is fixtures/structured_bindings.cpp.

struct Pair {
    unsigned first;
    unsigned second;
};

verified unsigned firsts(unsigned x)
    ensures (result == x)
{
    Pair pairs[2] = {{x, 0u}, {x, 0u}};
    for (auto& [c, d] : pairs) {
        c = 5u;
    }
    return pairs[0].first;
}

int main() {
    return 0;
}
