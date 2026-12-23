// The refused twin of memory_safety/member_values.cpp. Each division is by a
// member whose contents are not the value its test saw (SPEC.md MEM-062): the
// member is written again between the test and the use, the division is by
// another member, or only the object's initialization wrote the member, which
// names nothing. No division is proven defined (MEM-063), so no definition
// but the verified one is covered and no object is written. Compiled by
// tests/e2e/memory_safety_profile.sh.
struct Pair {
    unsigned a;
    unsigned b;
};

verified unsigned kept(unsigned value)
    ensures (result == value)
{
    return value;
}

unsigned rewritten(unsigned x, unsigned d) {
    Pair t;
    t.b = d;
    if (t.b != 0u) {
        t.b = 0u;
        return x / t.b;
    }
    return 0u;
}

unsigned other_member(unsigned x, unsigned d) {
    Pair t;
    t.a = 0u;
    t.b = d;
    if (t.b != 0u) {
        return x / t.a;
    }
    return 0u;
}

unsigned initialized_only(unsigned x, unsigned d) {
    Pair t = {x, d};
    if (t.b != 0u) {
        return t.a / t.b;
    }
    return 0u;
}
