// SPEC: CONSTRUCT-112
// Refused: a reference decomposition of an object reached through a pointer
// names storage this body does not track.
// The accepted counterpart is fixtures/structured_bindings.cpp.

struct Pair {
    unsigned first;
    unsigned second;
};

verified unsigned through(Pair* pair)
    ensures (result == 0u)
{
    auto& [a, b] = *pair;
    return a - a;
}

int main() {
    return 0;
}
