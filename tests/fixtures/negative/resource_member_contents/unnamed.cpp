// Refused under the memory safety profile: each division's definedness is not
// proven (SPEC.md MEM-063), since the contents of the member it divides by are
// not the value its test saw (MEM-062). Read by
// tests/unit/resource_contents_test.cpp, one function a refusal.

struct Pair {
    unsigned a;
    unsigned b;
};

struct Cells {
    unsigned c[2];
    unsigned n;
};

// A member written between the test and the use.
verified unsigned rewritten_member(unsigned x, unsigned d) {
    Pair t;
    t.b = d;
    if (t.b != 0u) {
        t.b = 0u;
        return x / t.b;
    }
    return 0u;
}

// A test of one object's member and a division by another's.
verified unsigned other_object_member(unsigned x, unsigned d) {
    Pair t;
    Pair u;
    t.b = d;
    u.b = 0u;
    if (t.b != 0u)
        return x / u.b;
    return 0u;
}

// A test of one member and a division by another member.
verified unsigned other_member(unsigned x, unsigned d) {
    Pair t;
    t.a = 0u;
    t.b = d;
    if (t.b != 0u)
        return x / t.a;
    return 0u;
}

// An element of an array member: nothing an array element stores is named.
verified unsigned element_of_member(unsigned x, unsigned d) {
    Cells s;
    s.c[1] = d;
    if (s.c[1] != 0u)
        return x / s.c[1];
    return 0u;
}

// A member no assignment wrote: aggregate initialization names nothing.
verified unsigned initialized_only(unsigned x, unsigned d) {
    Pair t{x, d};
    if (t.b != 0u)
        return t.a / t.b;
    return 0u;
}

// A member a copy of the object wrote: a copy names nothing.
verified unsigned copied(unsigned x, unsigned d) {
    Pair t;
    t.a = x;
    t.b = d;
    Pair u = t;
    if (u.b != 0u)
        return x / u.b;
    return 0u;
}

// A member written again on one route: the contents differ where the routes meet.
verified unsigned one_route_member(unsigned x, unsigned d) {
    Pair t;
    t.b = 1u;
    if (d > 3u)
        t.b = 0u;
    return x / t.b;
}

// Where routes that wrote a member meet, its contents are named by nothing,
// whatever each route stored.
verified unsigned joined_member(unsigned x, unsigned d) {
    Pair t;
    t.b = 1u;
    if (d > 3u)
        t.b = 2u;
    return x / t.b;
}

// A loop's head joins the members of an object written before it, so the
// contents its body reads are named by nothing.
verified unsigned around_loop(unsigned x, unsigned d) {
    Pair t;
    t.a = 0u;
    t.b = d;
    while (t.a < 2u) {
        if (t.b != 0u)
            return x / t.b;
        t.a = t.a + 1u;
    }
    return 0u;
}
