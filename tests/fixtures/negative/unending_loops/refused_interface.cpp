// SPEC: CORRECT-007
// The function of inline_interface.cpp with a contract that is false where it
// returns. It is refused for that alone: what a contract that is not proven
// states of a loop is nothing to refuse the module interface for.
export module refused_interface;

export inline verified unsigned reach(unsigned n)
    ensures (result == 1u && n % 2u == 1u)
{
    unsigned i = 0u;
    while (i != n)
        invariant (i % 2u == 0u)
    {
        i = i + 2u;
    }
    return 1u;
}
