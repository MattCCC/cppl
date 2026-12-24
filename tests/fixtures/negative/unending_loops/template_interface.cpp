// SPEC: CORRECT-007
// A template of a module is instantiated in the units that import the module,
// the arguments that this unit instantiates it at among them, as in
// inline_interface.cpp.
export module template_interface;

export template <typename T>
verified unsigned reach(T n)
    ensures (result == 1u && n % 2u == 0u)
{
    T i = 0u;
    while (i != n)
        invariant (i % 2u == 0u)
    {
        i = i + 2u;
    }
    return 1u;
}

template unsigned reach<unsigned>(unsigned);
