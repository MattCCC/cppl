// SPEC: CONTRACTCOMP-012, CONSTRUCT-058
// Member functions that return their object, so that calls can be chained.

struct Meter {
    unsigned value = 0u;

    verified Meter& add(unsigned n)
        ensures (value == old(value) + n)
    {
        value += n;
        return *this;
    }

    verified Meter& operator+=(unsigned n)
        ensures (value == old(value) + n)
    {
        value += n;
        return *this;
    }

    verified Meter& operator++()
        ensures (value == old(value) + 1u)
    {
        ++value;
        return *this;
    }

    verified Meter operator++(int)
        ensures (result.value == old(value) && value == old(value) + 1u)
    {
        const Meter before = *this;
        ++value;
        return before;
    }
};

verified unsigned true_chained_calls()
    ensures (result == 3u)
{
    Meter m;
    m.add(1u).add(2u);
    return m.value;
}

verified unsigned true_compound_assignment()
    ensures (result == 5u)
{
    Meter m;
    m += 5u;
    return m.value;
}

verified unsigned true_prefix_then_member()
    ensures (result == 1u)
{
    Meter m;
    return (++m).value;
}

verified unsigned true_postfix_then_member()
    ensures (result == 0u)
{
    Meter m;
    return m++.value;
}

verified unsigned false_postfix_gives_the_new_value()
    ensures (result == 1u)
{
    Meter m;
    return m++.value;
}
