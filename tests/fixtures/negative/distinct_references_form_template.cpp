// SPEC: STORAGE-012
//
// A function template states no objects apart.
template <class T>
verified T templated(T& a, T& b)
    expects (&a != &b)
    ensures (result == old(b))
{
    a = 1u;
    return b;
}

verified unsigned use()
    ensures (result == 2u)
{
    unsigned x = 0u;
    unsigned y = 2u;
    return templated(x, y);
}
