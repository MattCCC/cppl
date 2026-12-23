// The value an assignment stores in a member of a local class object, under
// the profile. Each division is by a member that a test of the same member
// bounds or that holds a value written: the member is written by `=`, through
// a pointer to the object, in a member of class type, and by a compound
// assignment. The program names the member's contents where it is written
// (SPEC.md MEM-062, MEM-066), so its reads are one value, the kernel proves
// each division defined (MEM-063), and the profile covers every definition.
// The verified function makes the unit one the compile verifies. The refused
// twin is negative/resource_member_contents/member_values_unknown.cpp.
struct Pair {
    unsigned a;
    unsigned b;
};

struct Outer {
    unsigned n;
    Pair inner;
};

verified unsigned kept(unsigned value)
    ensures (result == value)
{
    return value;
}

unsigned assigned(unsigned x, unsigned d) {
    Pair t;
    t.a = x;
    t.b = d;
    if (t.b != 0u) {
        return t.a / t.b;
    }
    return 0u;
}

unsigned through(unsigned x, unsigned d) {
    Pair t;
    Pair* p = &t;
    p->b = d;
    if (t.b != 0u) {
        return x / p->b;
    }
    return 0u;
}

unsigned nested(unsigned x, unsigned d) {
    Outer o;
    o.inner.b = d;
    if (o.inner.b != 0u) {
        return x / o.inner.b;
    }
    return 0u;
}

unsigned compounded(unsigned x) {
    Pair t = {0u, 0u};
    t.b = 1u;
    t.b += 1u;
    return x / t.b;
}
