// SPEC: STORAGE-012
//
// One object handed for both parameters: the call would return 1 where the caller
// claims 3.
verified unsigned keep_second(unsigned& a, unsigned& b)
    expects (&a != &b)
    ensures (result == old(b))
{
    a = 1u;
    return b;
}

verified unsigned same_object()
    ensures (result == 3u)
{
    unsigned x = 3u;
    return keep_second(x, x);
}
