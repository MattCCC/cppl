// A pointer may stand on an element or one behind the last of its array, and
// nowhere else, whether or not it is read; two of them are compared by order
// only within one array; and null is not an element ([expr.add]/4).
//
// SPEC: CONSTRUCT-012, CONSTRUCT-023, DEFINEDBEHAVIOR-006, DEFINEDBEHAVIOR-007, DEFINEDBEHAVIOR-008

namespace pointer_steps {

verified unsigned true_reads_a_later_element()
    ensures (result == 3u)
{
    const unsigned a[4] = {1u, 2u, 3u, 4u};
    const unsigned* p = a;
    return *(p + 2);
}

verified unsigned false_reads_behind_the_last()
    ensures (result == result)
{
    const unsigned a[4] = {1u, 2u, 3u, 4u};
    const unsigned* p = a;
    return *(p + 4);
}

// Forming the pointer is enough.
verified unsigned false_steps_two_behind_the_last()
    ensures (result == 1u)
{
    const unsigned a[4] = {1u, 2u, 3u, 4u};
    const unsigned* p = a + 5;
    return p == nullptr ? 0u : 1u;
}

verified unsigned true_stands_behind_the_last()
    ensures (result == 1u)
{
    const unsigned a[4] = {1u, 2u, 3u, 4u};
    const unsigned* p = a + 4;
    return p == nullptr ? 0u : 1u;
}

verified unsigned false_steps_before_the_first()
    ensures (result == 1u)
{
    const unsigned a[4] = {1u, 2u, 3u, 4u};
    const unsigned* p = a;
    --p;
    return a[0];
}

verified long true_distance()
    ensures (result == 3)
{
    const unsigned a[4] = {1u, 2u, 3u, 4u};
    return &a[3] - &a[0];
}

verified long false_distance_in_bytes()
    ensures (result == 12)
{
    const unsigned a[4] = {1u, 2u, 3u, 4u};
    return &a[3] - &a[0];
}

verified long false_distance_of_two_arrays()
    ensures (result == result)
{
    const unsigned a[2] = {1u, 2u};
    const unsigned b[2] = {1u, 2u};
    return &a[0] - &b[0];
}

verified bool true_order_in_one_array()
    ensures (result)
{
    const unsigned a[2] = {1u, 2u};
    return &a[0] < &a[1];
}

// Which of two objects lies first is not specified.
verified bool false_order_of_two_objects()
    ensures (result)
{
    const unsigned a = 1u;
    const unsigned b = 2u;
    return &a < &b;
}

verified bool true_two_objects_differ()
    ensures (!result)
{
    const unsigned a = 1u;
    const unsigned b = 1u;
    return &a == &b;
}

verified unsigned false_reads_null(const unsigned* p)
    ensures (result == result)
{
    return *p;
}

verified unsigned true_reads_what_is_not_null(const unsigned* p)
    expects (p == nullptr || readable(p))
    ensures (result == result)
{
    if (p != nullptr) {
        return *p;
    }
    return 0u;
}

// Not null is not enough: it may name an object that is gone.
verified unsigned false_not_null_is_readable(const unsigned* p)
    expects (p != nullptr)
    ensures (result == result)
{
    return *p;
}

verified unsigned false_writes_through_what_is_readable(unsigned* p)
    expects (readable(p))
    ensures (result == 1u)
{
    *p = 1u;
    return 1u;
}

} // namespace pointer_steps
