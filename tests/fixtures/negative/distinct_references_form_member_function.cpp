// SPEC: STORAGE-012
//
// A member function states no objects apart.
struct Holder {
    unsigned held;

    verified unsigned member_function(unsigned& a, unsigned& b)
        expects (&a != &b)
        ensures (result == old(b))
    {
        a = 1u;
        return b;
    }
};
