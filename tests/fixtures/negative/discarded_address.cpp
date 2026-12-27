// SPEC: DEFINEDBEHAVIOR-010, STORAGE-004
verified unsigned after_address()
    ensures (true)
{
    unsigned x;
    (void)&x;
    return x;
}

verified unsigned one_assignment(bool b)
    ensures (true)
{
    unsigned x;
    unsigned y = 0u;
    b ? x = 1u : ++y;
    return x;
}
