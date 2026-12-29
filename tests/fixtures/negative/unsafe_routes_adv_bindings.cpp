// SPEC: UNSAFE-003, UNSAFE-005, CONSTRUCT-112
// Storage an unsafe block reaches through a structured binding by another
// route, attacked (SPEC.md UNSAFE-003, UNSAFE-005, CONSTRUCT-112; TRUST.md
// TCB-UNSAFE-002). The block writes through a reference local bound to a
// binding's name, through a binding of a binding's member, through the name
// of an array's element and of a bit-field, through a copy's name at the
// address of its neighbour, through a callee handed the name, through
// `const_cast` of a `const` binding and through an `auto&&` binding; a lambda
// in the block capturing the name is refused by name. Each claim that the
// object kept its value must be refused. The accepted counterparts are in
// `unsafe_routes_adversarial.cpp`.

struct Pair {
    unsigned a;
    unsigned b;
};

struct Outer {
    Pair inner;
    unsigned k;
};

struct Bits {
    unsigned low : 4;
    unsigned high : 4;
};

void poke(unsigned& r) {
    r = 9u;
}

verified unsigned via_reference(unsigned x)
    ensures (result == 5u)
{
    Pair pair{5u, 6u};
    auto& [a, b] = pair;
    unsigned& r = a;
    unsafe {
        r = 9u;
    }
    return pair.a;
}

verified unsigned nested_binding(unsigned x)
    ensures (result == 5u)
{
    Outer outer{{5u, 6u}, 7u};
    auto& [inner, k] = outer;
    auto& [a, b] = inner;
    unsafe {
        a = 9u;
    }
    return outer.inner.a;
}

verified unsigned array_binding(unsigned x)
    ensures (result == 1u)
{
    unsigned arr[2] = {1u, 2u};
    auto& [p, q] = arr;
    unsafe {
        p = 9u;
    }
    return arr[0];
}

verified unsigned bit_binding(unsigned x)
    ensures (result == 3u)
{
    Bits bits{3u, 4u};
    auto& [low, high] = bits;
    unsafe {
        low = 9u;
    }
    return bits.low;
}

verified unsigned captured(unsigned x)
    ensures (result == 5u)
{
    Pair pair{5u, 6u};
    auto& [a, b] = pair;
    unsafe {
        [&a] {
            a = 9u;
        }();
    }
    return pair.a;
}

verified unsigned copy_neighbour(unsigned x)
    ensures (result == 5u)
{
    Pair pair{5u, 6u};
    auto [a, b] = pair;
    unsigned& r = b;
    unsafe {
        (&r)[-1] = 9u;
    }
    return a;
}

verified unsigned handed(unsigned x)
    ensures (result == 5u)
{
    Pair pair{5u, 6u};
    auto& [a, b] = pair;
    unsafe {
        poke(a);
    }
    return pair.a;
}

verified unsigned const_binding(unsigned x)
    ensures (result == 5u)
{
    Pair pair{5u, 6u};
    const auto& [a, b] = pair;
    unsafe {
        const_cast<unsigned&>(a) = 9u;
    }
    return pair.a;
}

verified unsigned forwarded(unsigned x)
    ensures (result == 5u)
{
    Pair pair{5u, 6u};
    auto&& [a, b] = pair;
    unsafe {
        a = 9u;
    }
    return pair.a;
}
