// A reference to a part of an object - a member, an element - writes that part
// and no other, in the function that binds it and in the one it is passed to.

struct Pair {
    unsigned first;
    unsigned second;
};

verified void write_through(unsigned& target, unsigned value)
    ensures (target == value)
{
    target = value;
}

verified unsigned true_reference_to_a_member()
    ensures (result == 7u)
{
    Pair p{1u, 2u};
    unsigned& r = p.second;
    r = 6u;
    return p.first + p.second;
}

verified unsigned false_reference_to_a_member_writes_the_other()
    ensures (result == 8u)
{
    Pair p{1u, 2u};
    unsigned& r = p.second;
    r = 6u;
    return p.first + p.second;
}

verified unsigned true_reference_to_an_element()
    ensures (result == 9u)
{
    unsigned values[3] = {1u, 2u, 3u};
    unsigned& r = values[1];
    r = 5u;
    return values[0] + values[1] + values[2];
}

verified unsigned false_reference_to_an_element_is_a_copy()
    ensures (result == 6u)
{
    unsigned values[3] = {1u, 2u, 3u};
    unsigned& r = values[1];
    r = 5u;
    return values[0] + values[1] + values[2];
}

verified unsigned true_callee_writes_a_member()
    ensures (result == 8u)
{
    Pair p{1u, 2u};
    write_through(p.first, 6u);
    return p.first + p.second;
}

verified unsigned false_callee_writes_both_members()
    ensures (result == 12u)
{
    Pair p{1u, 2u};
    write_through(p.first, 6u);
    return p.first + p.second;
}

verified unsigned true_callee_writes_an_element()
    ensures (result == 12u)
{
    unsigned values[3] = {1u, 2u, 3u};
    write_through(values[2], 9u);
    return values[0] + values[1] + values[2];
}

verified unsigned false_callee_leaves_the_element()
    ensures (result == 6u)
{
    unsigned values[3] = {1u, 2u, 3u};
    write_through(values[2], 9u);
    return values[0] + values[1] + values[2];
}

verified unsigned true_reference_to_a_reference()
    ensures (result == 3u)
{
    unsigned x = 1u;
    unsigned& r = x;
    unsigned& s = r;
    s = 3u;
    return x;
}

verified unsigned true_const_reference_reads_the_later_value()
    ensures (result == 5u)
{
    unsigned x = 1u;
    const unsigned& r = x;
    x = 5u;
    return r;
}

verified unsigned true_temporary_is_written_through_its_reference(unsigned x)
    expects (x < 100u)
    ensures (result == x + 2u)
{
    unsigned&& r = x + 1u;
    r += 1u;
    return r;
}

verified unsigned false_temporary_is_the_variable(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    unsigned&& r = x + 1u;
    r += 1u;
    return r;
}
