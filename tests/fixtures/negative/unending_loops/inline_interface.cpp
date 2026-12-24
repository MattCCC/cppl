// SPEC: CORRECT-007
// An inline function of a module is compiled in every unit that imports the
// module, and Clang lets it return there where this loop does not end. So the
// module interface is not written; the unit itself compiles.
export module inline_interface;

export inline verified unsigned reach(unsigned n)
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
