// Storage an unsafe block reaches by another name, attacked (SPEC.md
// UNSAFE-003, UNSAFE-005; TRUST.md TCB-UNSAFE-002). A reference to a local or
// to a member, a pointer formed inside the block to a member, the object of a
// structured binding the block reads it by, and an array a binding names: each
// write lands in storage a claim reads after the block, or on the path of its
// exit, and every such claim must be refused. The accepted counterparts are in
// `unsafe_exits_adversarial.cpp`.
struct Pair {
    unsigned a;
    unsigned b;
};

verified unsigned through_reference(unsigned x)
    ensures (result == 5u)
{
    unsigned v = 5u;
    unsigned& r = v;
    unsafe {
        r = 9u;
    }
    return v;
}

verified unsigned member_reference(unsigned x)
    ensures (result == 5u)
{
    Pair pair{5u, 6u};
    unsigned& m = pair.a;
    unsafe {
        m = 9u;
    }
    return pair.a;
}

verified unsigned member_pointer(unsigned x)
    ensures (result == 6u)
{
    Pair pair{5u, 6u};
    unsafe {
        unsigned* p = &pair.a;
        p[1] = 9u;
    }
    return pair.b;
}

verified unsigned read_by_binding(unsigned x)
    ensures (result == 5u)
{
    Pair pair{5u, 6u};
    auto& [a, b] = pair;
    unsafe {
        pair.a = 9u;
    }
    return a;
}

verified unsigned array_binding(unsigned x)
    ensures (result == 5u)
{
    unsigned values[2] = {5u, 6u};
    auto& [p, q] = values;
    unsafe {
        p = 9u;
    }
    return values[0];
}

// The `break` leaves the loop from the block's end state, after the write.
verified unsigned reference_exit(unsigned x)
    ensures (result == 5u)
{
    unsigned v = 5u;
    unsigned& r = v;
    unsigned i = 0u;
    while (i < 1u)
        invariant (i <= 1u)
        decreases (1u - i)
    {
        i = i + 1u;
        unsafe {
            r = 9u;
            break;
        }
    }
    return v;
}
