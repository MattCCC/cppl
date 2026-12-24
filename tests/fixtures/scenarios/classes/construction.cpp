// SPEC: CLASS-004, CONTRACT-011
// What an object holds when its constructor returns, and in which order its
// members get there.

struct Counter {
    unsigned value = 3u;
    unsigned limit = 10u;

    Counter() = default;

    verified explicit Counter(unsigned start)
        ensures (value == start && limit == 10u)
        : value(start)
    {}
};

// Members are initialized in the order they are declared, not in the order the
// constructor writes them.
struct Ordered {
    unsigned first;
    unsigned second;

    verified explicit Ordered(unsigned x)
        ensures (first == x && second == x + 1u)
        : first(x), second(first + 1u)
    {}
};

struct Delegating {
    unsigned value;

    verified explicit Delegating(unsigned x)
        ensures (value == x)
        : value(x)
    {}

    verified Delegating()
        ensures (value == 8u)
        : Delegating(7u)
    {
        ++value;
    }
};

verified unsigned true_default_member_values()
    ensures (result == 13u)
{
    const Counter c;
    return c.value + c.limit;
}

verified unsigned true_constructor_overrides_one_member()
    ensures (result == 11u)
{
    const Counter c(1u);
    return c.value + c.limit;
}

verified unsigned false_constructor_overrides_both()
    ensures (result == 4u)
{
    const Counter c(1u);
    return c.value + c.limit;
}

verified unsigned true_member_from_an_earlier_member()
    ensures (result == 6u)
{
    const Ordered o(5u);
    return o.second;
}

verified unsigned true_delegated_then_changed()
    ensures (result == 8u)
{
    const Delegating d;
    return d.value;
}

struct Aggregate {
    unsigned a;
    unsigned b = 4u;
    unsigned c;
};

verified unsigned true_aggregate_rest_is_zero()
    ensures (result == 5u)
{
    const Aggregate x{1u};
    return x.a + x.b + x.c;
}

verified unsigned true_designated_members()
    ensures (result == 9u)
{
    const Aggregate x{.a = 2u, .c = 3u};
    return x.a + x.b + x.c;
}

verified unsigned true_copy_is_apart()
    ensures (result == 1u)
{
    Counter first(1u);
    Counter second = first;
    second.value = 9u;
    return first.value;
}

verified unsigned false_copy_is_shared()
    ensures (result == 9u)
{
    Counter first(1u);
    Counter second = first;
    second.value = 9u;
    return first.value;
}

verified unsigned true_assignment_copies_every_member()
    ensures (result == 11u)
{
    Counter first(1u);
    Counter second(5u);
    second = first;
    first.value = 7u;
    return second.value + second.limit;
}

verified unsigned true_self_assignment()
    ensures (result == 1u)
{
    Counter c(1u);
    Counter& same = c;
    c = same;
    return c.value;
}
