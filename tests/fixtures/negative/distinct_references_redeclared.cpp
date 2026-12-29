// SPEC: STORAGE-012
//
// Two declarations of one function that do not state the same objects apart
// state different contracts.
verified unsigned keep_second(unsigned& a, unsigned& b)
    expects (&a != &b)
    ensures (result == old(b));

verified unsigned keep_second(unsigned& a, unsigned& b)
    ensures (result == old(b))
{
    a = 1u;
    return b;
}
