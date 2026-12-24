// SPEC: CORRECT-005, CORRECT-007
// The loop stands in a function that this unit alone compiles, and an inline
// function reaches it through another. The units that import the module compile
// the inline one, whose call need not return.
export module caller_interface;

verified unsigned relays(unsigned n)
    ensures (result == 1u && n % 2u == 0u);

export inline verified unsigned calls_relays(unsigned n)
    ensures (result == 1u && n % 2u == 0u)
{
    return relays(n);
}

verified unsigned reach(unsigned n)
    ensures (result == 1u && n % 2u == 0u)
{
    unsigned i = 0u;
    while (i != n)
        invariant (i % 2u == 0u)
    {
        i = i + 2u;
    }
    return 1u;
}

verified unsigned relays(unsigned n)
    ensures (result == 1u && n % 2u == 0u)
{
    return reach(n);
}
