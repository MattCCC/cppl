// SPEC: CORRECT-007, LOOP-004, MODULE-001
// Functions that every unit importing this module compiles itself. Each loop is
// shown to end, so Clang may assume there that it does, and the module
// interface is written (tests/negative/unending_loops.sh).
export module measured_interface;

export inline verified unsigned counted_inline(unsigned n)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i != n)
        invariant (i <= n)
        decreases (n - i)
    {
        i = i + 1u;
    }
    return i;
}

export verified constexpr unsigned counted_constexpr(unsigned n)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i != n)
        invariant (i <= n)
        decreases (n - i)
    {
        i = i + 1u;
    }
    return i;
}

export template <typename T>
verified unsigned counted_template(T n)
    ensures (result == n)
{
    T i = 0u;
    while (i != n)
        invariant (i <= n)
        decreases (n - i)
    {
        i = i + 1u;
    }
    return i;
}

template unsigned counted_template<unsigned>(unsigned);

export inline verified unsigned calls_counted(unsigned n)
    ensures (result == n)
{
    return counted_inline(n);
}
