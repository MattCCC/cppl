// SPEC: STORAGE-002, STORAGE-011, EXPR-002
// Two names may reach one object, and a write through one changes both.

verified unsigned false_two_references_are_apart(unsigned& a, unsigned& b)
    ensures (result == old(b))
{
    a = 1u;
    return b;
}

verified unsigned true_apart_by_the_contract(unsigned& a, unsigned& b)
    expects (&a != &b)
    ensures (result == old(b))
{
    a = 1u;
    return b;
}

verified void false_swap_is_a_swap_of_sums(unsigned& a, unsigned& b)
    ensures (a == old(a) + old(b))
{
    a = a + b;
    b = 0u;
}

verified void true_swap(unsigned& a, unsigned& b)
    ensures (a == old(b) && b == old(a))
{
    const unsigned t = a;
    a = b;
    b = t;
}

verified void false_swap_without_a_temporary(unsigned& a, unsigned& b)
    ensures (a == old(b) && b == old(a))
{
    a = a + b;
    b = a - b;
    a = a - b;
}

verified unsigned true_reference_to_a_local()
    ensures (result == 5u)
{
    unsigned x = 1u;
    unsigned& r = x;
    r = 5u;
    return x;
}

verified unsigned false_reference_is_a_copy()
    ensures (result == 1u)
{
    unsigned x = 1u;
    unsigned& r = x;
    r = 5u;
    return x;
}

verified unsigned true_pointer_to_a_local()
    ensures (result == 5u)
{
    unsigned x = 1u;
    unsigned* p = &x;
    *p = 5u;
    return x;
}

verified unsigned false_const_reference_stays(const unsigned& a, unsigned& b)
    ensures (result == old(a))
{
    b = b + 1u;
    return a;
}

verified unsigned true_two_pointers_one_object()
    ensures (result == 6u)
{
    unsigned x = 1u;
    unsigned* p = &x;
    unsigned* q = p;
    *p = 5u;
    *q = *q + 1u;
    return x;
}

verified void add_to_both(unsigned& a, unsigned& b)
    ensures (true)
{
    a = a + 1u;
    b = b + 1u;
}

verified unsigned true_the_same_object_twice()
    ensures (true)
{
    unsigned x = 0u;
    add_to_both(x, x);
    return x;
}

verified void increment(unsigned& a, unsigned& b)
    ensures (a == old(a) + 1u)
{
    ++a;
    b = a;
}

verified unsigned true_one_object_for_two_parameters()
    ensures (result == 1u)
{
    unsigned x = 0u;
    increment(x, x);
    return x;
}

struct Pair {
    unsigned first;
    unsigned second;
};

verified unsigned true_members_are_apart(Pair& p)
    ensures (result == old(p.second))
{
    p.first = 1u;
    return p.second;
}

verified unsigned false_objects_are_apart(Pair& p, Pair& q)
    ensures (result == old(q.first))
{
    p.first = 1u;
    return q.first;
}

verified unsigned true_different_members_of_two_objects(Pair& p, Pair& q)
    ensures (result == old(q.second))
{
    p.first = 1u;
    return q.second;
}

verified unsigned false_member_and_a_plain_reference(Pair& p, unsigned& x)
    ensures (result == old(x))
{
    p.first = 1u;
    return x;
}
