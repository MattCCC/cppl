// SPEC: CORRECT-007
// A constexpr function is inline without the word: it is compiled in every unit
// that imports the module, as in inline_interface.cpp.
export module constexpr_interface;

export verified constexpr unsigned reach(unsigned n)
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
