// SPEC: CONSTRUCT-112
// Refused: a decomposition with static storage outlives the call, so its
// members are not storage of this body.
// The accepted counterpart is fixtures/structured_bindings.cpp.

struct Pair {
    unsigned first;
    unsigned second;
};

verified unsigned kept(unsigned x)
    ensures (result == 1u)
{
    static auto [a, b] = Pair{1u, 2u};
    return a;
}

int main() {
    return 0;
}
