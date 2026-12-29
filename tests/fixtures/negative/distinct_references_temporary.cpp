// SPEC: STORAGE-012
//
// A temporary is no place of the calling body, so nothing is shown of it.
verified unsigned first_of(const unsigned& a, const unsigned& b)
    expects (&a != &b)
    ensures (result == a)
{
    return a;
}

verified unsigned temporary()
    ensures (result == 1u)
{
    unsigned x = 1u;
    return first_of(x, 5u);
}
