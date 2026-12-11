// SPEC: CONSTRUCT-112
// Refused: a name bound to a member that is an object of its own, rather
// than one modeled value, is not modeled.
// The accepted counterpart is fixtures/structured_bindings.cpp.

struct Pair {
    unsigned first;
    unsigned second;
};

struct Outer {
    Pair inner;
    unsigned tail;
};

verified unsigned tail_of(Outer outer)
    ensures (result == outer.tail)
{
    auto [inner, tail] = outer;
    return tail;
}

int main() {
    return 0;
}
