// Storage an unsafe block writes through a structured binding's name, attacked
// (SPEC.md UNSAFE-003, UNSAFE-005; TRUST.md TCB-UNSAFE-002). A name a
// reference decomposition binds designates a member of the object, and one a
// copy binds designates a member of the copy: the block's write lands there,
// and every claim that it did not must be refused. A copy of an array is an
// array of its own, so a callee handed one element reaches the next. The
// accepted counterparts are in `unsafe_exits_adversarial.cpp`.
struct Pair {
    unsigned a;
    unsigned b;
};

verified unsigned through_binding(unsigned x)
    ensures (result == 5u)
{
    Pair pair{5u, 6u};
    auto& [a, b] = pair;
    unsafe {
        a = 9u;
    }
    return pair.a;
}

verified unsigned second_binding(unsigned x)
    ensures (result == 6u)
{
    Pair pair{5u, 6u};
    auto& [a, b] = pair;
    unsafe {
        b = 9u;
    }
    return pair.b;
}

verified unsigned copied_binding(unsigned x)
    ensures (result == 5u)
{
    Pair pair{5u, 6u};
    auto [a, b] = pair;
    unsafe {
        a = 9u;
    }
    return a;
}

void poke(unsigned& r) {
    (&r)[1] = 50u;
}

verified unsigned copied_array(unsigned x)
    ensures (result == 2u)
{
    unsigned arr[2] = {1u, 2u};
    auto [a, b] = arr;
    unsafe {
        poke(a);
    }
    return b;
}
