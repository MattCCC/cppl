// SPEC: CLASS-020, STORAGE-012
// A copy is an object of its own, a reference is not, and a part that was not
// written keeps its value.

struct Pair {
    unsigned first;
    unsigned second;
};

struct Row {
    unsigned cells[3];
};

struct Counter {
    unsigned value;

    verified void bump()
        expects (value < 100u)
        ensures (value == old(value) + 1u)
    {
        ++value;
    }

    verified unsigned get() const
        ensures (result == value)
    {
        return value;
    }
};

struct Outer {
    Pair inner;
    unsigned tail;
};

verified unsigned true_copy_is_an_object_of_its_own()
    ensures (result == 1u)
{
    Pair a{1u, 2u};
    Pair b = a;
    b.first = 9u;
    return a.first;
}

verified unsigned false_copy_shares_its_source()
    ensures (result == 9u)
{
    Pair a{1u, 2u};
    Pair b = a;
    b.first = 9u;
    return a.first;
}

verified unsigned true_reference_is_the_object()
    ensures (result == 9u)
{
    Pair a{1u, 2u};
    Pair& b = a;
    b.first = 9u;
    return a.first;
}

verified unsigned true_assignment_copies_the_value_then()
    ensures (result == 2u)
{
    Pair a{1u, 2u};
    Pair b{3u, 4u};
    b = a;
    a.second = 7u;
    return b.second;
}

verified unsigned false_assignment_binds_the_two()
    ensures (result == 7u)
{
    Pair a{1u, 2u};
    Pair b{3u, 4u};
    b = a;
    a.second = 7u;
    return b.second;
}

verified void swap_parts(Pair& p)
    ensures (p.first == old(p.second) && p.second == old(p.first))
{
    const unsigned kept = p.first;
    p.first = p.second;
    p.second = kept;
}

verified unsigned true_swapped_twice()
    ensures (result == 1u)
{
    Pair a{1u, 2u};
    swap_parts(a);
    swap_parts(a);
    return a.first;
}

verified unsigned false_swapped_once()
    ensures (result == 1u)
{
    Pair a{1u, 2u};
    swap_parts(a);
    return a.first;
}

verified void false_two_references_are_two_objects(unsigned& a, unsigned& b)
    ensures (a == 1u && b == 2u)
{
    a = 1u;
    b = 2u;
}

verified void true_last_reference_written(unsigned& a, unsigned& b)
    ensures (b == 2u)
{
    a = 1u;
    b = 2u;
}

verified unsigned true_array_member_is_copied()
    ensures (result == 1u)
{
    Row a{{1u, 2u, 3u}};
    Row b = a;
    b.cells[0] = 9u;
    return a.cells[0];
}

verified unsigned false_array_member_is_shared()
    ensures (result == 9u)
{
    Row a{{1u, 2u, 3u}};
    Row b = a;
    b.cells[0] = 9u;
    return a.cells[0];
}

verified unsigned true_bumped_twice()
    ensures (result == 2u)
{
    Counter c{0u};
    c.bump();
    c.bump();
    return c.get();
}

verified unsigned false_copy_bumps_its_source()
    ensures (result == 1u)
{
    Counter c{0u};
    Counter d = c;
    d.bump();
    return c.get();
}

verified void clears_its_copy(Pair p)
    ensures (true)
{
    p.first = 0u;
}

verified unsigned true_argument_by_value_is_kept()
    ensures (result == 1u)
{
    Pair a{1u, 2u};
    clears_its_copy(a);
    return a.first;
}

verified Pair made(unsigned n)
    expects (n < 100u)
    ensures (result.first == n && result.second == n + 1u)
{
    return Pair{n, n + 1u};
}

verified unsigned true_returned_object()
    ensures (result == 5u)
{
    const Pair p = made(4u);
    return p.second;
}

verified unsigned false_returned_object_is_swapped()
    ensures (result == 4u)
{
    const Pair p = made(4u);
    return p.second;
}

verified unsigned true_other_element_is_kept()
    ensures (result == 1u)
{
    unsigned a[3] = {1u, 2u, 3u};
    a[1] = 9u;
    return a[0];
}

verified unsigned false_written_index_may_be_the_read_one(unsigned i)
    expects (i < 3u)
    ensures (result == 1u)
{
    unsigned a[3] = {1u, 2u, 3u};
    a[i] = 9u;
    return a[0];
}

verified unsigned true_written_index_is_another(unsigned i)
    expects (0u < i && i < 3u)
    ensures (result == 1u)
{
    unsigned a[3] = {1u, 2u, 3u};
    a[i] = 9u;
    return a[0];
}

verified unsigned false_one_past_the_end_is_read()
    ensures (true)
{
    unsigned a[3] = {1u, 2u, 3u};
    const unsigned i = 3u;
    return a[i];
}

verified unsigned true_last_element_is_read()
    ensures (result == 3u)
{
    unsigned a[3] = {1u, 2u, 3u};
    const unsigned i = 2u;
    return a[i];
}

verified unsigned true_elements_not_given_are_zero()
    ensures (result == 0u)
{
    unsigned a[3] = {1u};
    return a[2];
}

verified unsigned false_value_never_given_is_read()
    ensures (true)
{
    unsigned x;
    return x;
}

verified unsigned false_value_given_on_one_path_is_read(bool on)
    ensures (true)
{
    unsigned x;
    if (on) {
        x = 1u;
    }
    return x;
}

verified unsigned true_value_given_on_both_paths(bool on)
    ensures (result >= 1u)
{
    unsigned x;
    if (on) {
        x = 1u;
    } else {
        x = 2u;
    }
    return x;
}

verified unsigned true_part_of_a_part()
    ensures (result == 4u)
{
    Outer o{{3u, 4u}, 5u};
    Outer copy = o;
    o.inner.second = 8u;
    return copy.inner.second;
}
