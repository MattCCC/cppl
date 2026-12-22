// Local objects of a trivial class under the profile: initialized by a braced
// list, by default and by a copy, assigned whole, written and read through
// `.`, `->` and a pointer to a member. Each member is written before it is
// read, so the resource checker certifies each body and the profile covers
// both definitions (SPEC.md MEM-066). The verified function, which gives the
// unit its checked erased bytes, holds such an object too.
struct Pair {
    unsigned first;
    unsigned second;
};

verified unsigned leaf(unsigned value)
    ensures (result == value)
{
    Pair p = {value, 0u};
    return p.first;
}

unsigned pairs(unsigned a) {
    Pair p = {a, 2u};
    Pair* q = &p;
    q->second = a;
    unsigned* m = &p.first;
    Pair d;
    d.first = *m;
    d.second = 1u;
    Pair c = d;
    c = p;
    return c.second;
}
