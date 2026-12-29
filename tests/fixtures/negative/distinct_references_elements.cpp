// SPEC: STORAGE-012
//
// Two elements at indices nothing shows to differ.
verified unsigned keep_second(unsigned& a, unsigned& b)
    expects (&a != &b)
    ensures (result == old(b))
{
    a = 1u;
    return b;
}

verified unsigned elements(unsigned i, unsigned j)
    expects (i < 4u && j < 4u)
    ensures (result == 0u)
{
    unsigned cells[4] = {0u, 0u, 0u, 0u};
    return keep_second(cells[i], cells[j]);
}
