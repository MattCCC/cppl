// SPEC: CLASS-008, CLASS-010, CONTRACT-008
// Member functions: what `const` keeps, what `mutable` gives up, which overload
// a call selects, static members, operators.

struct Meter {
    unsigned value = 0u;
    mutable unsigned reads = 0u;

    verified unsigned read() const
        ensures (result == value)
    {
        ++reads;
        return value;
    }

    verified void add(unsigned n)
        ensures (value == old(value) + n)
    {
        value += n;
    }

    verified bool operator==(const Meter& other) const
        ensures (result == (value == other.value))
    {
        return value == other.value;
    }

    static verified unsigned twice(unsigned x)
        ensures (result == 2u * x)
    {
        return 2u * x;
    }
};

verified unsigned true_const_call_keeps_the_value()
    ensures (result == 4u)
{
    Meter m;
    m.add(4u);
    m.read();
    return m.value;
}

verified unsigned false_const_call_keeps_mutable_members()
    ensures (result == 0u)
{
    Meter m;
    m.read();
    return m.reads;
}

verified unsigned true_static_member()
    ensures (result == 8u)
{
    return Meter::twice(4u);
}

verified bool true_operator()
    ensures (result == true)
{
    Meter a;
    Meter b;
    a.add(1u);
    b.add(1u);
    return a == b;
}

verified bool false_operator_compares_identity()
    ensures (result == false)
{
    Meter a;
    Meter b;
    return a == b;
}

struct Overloads {
    verified unsigned pick(int) const
        ensures (result == 1u)
    {
        return 1u;
    }

    verified unsigned pick(unsigned) const
        ensures (result == 2u)
    {
        return 2u;
    }

    verified unsigned pick(long long) const
        ensures (result == 3u)
    {
        return 3u;
    }
};

verified unsigned true_overload_for_an_int()
    ensures (result == 1u)
{
    const Overloads o;
    return o.pick(1);
}

verified unsigned true_overload_for_an_unsigned()
    ensures (result == 2u)
{
    const Overloads o;
    return o.pick(1u);
}

verified unsigned true_overload_for_a_promoted_byte()
    ensures (result == 1u)
{
    const Overloads o;
    const unsigned char c = 1;
    return o.pick(c);
}

verified unsigned false_overload_by_size()
    ensures (result == 2u)
{
    const Overloads o;
    const unsigned char c = 1;
    return o.pick(c);
}

verified unsigned true_two_objects_are_apart()
    ensures (result == 1u)
{
    Meter a;
    Meter b;
    a.add(1u);
    b.add(5u);
    return a.value;
}
