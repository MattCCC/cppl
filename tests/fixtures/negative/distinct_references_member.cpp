// SPEC: STORAGE-012
//
// A member of the object and a reference the function is handed, which may
// designate that member.
verified unsigned keep_second(unsigned& a, unsigned& b)
    expects (&a != &b)
    ensures (result == old(b))
{
    a = 1u;
    return b;
}

struct Counter {
    unsigned hits;

    verified unsigned with(unsigned& other)
        ensures (result == old(other))
    {
        return keep_second(hits, other);
    }
};
