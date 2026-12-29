// SPEC: ARITH-006, ARITH-008, DEFINEDBEHAVIOR-010
// An element selected by a computed index: the write changes that element and
// no other, and the read gives what it holds.

verified unsigned true_remainder_selects_the_element_written()
    ensures (result == 9u)
{
    unsigned arr[3] = {1u, 2u, 3u};
    unsigned a = 5u;
    arr[a % 3u] = 9u;
    return arr[2];
}

verified unsigned true_remainder_leaves_the_other_elements()
    ensures (result == 3u)
{
    unsigned arr[3] = {1u, 2u, 3u};
    unsigned a = 5u;
    arr[a % 3u] = 9u;
    return arr[0] + arr[1];
}

verified unsigned false_remainder_selects_another_element()
    ensures (result == 9u)
{
    unsigned arr[3] = {1u, 2u, 3u};
    unsigned a = 5u;
    arr[a % 3u] = 9u;
    return arr[1];
}

verified unsigned true_quotient_selects_the_element_written()
    ensures (result == 9u)
{
    unsigned arr[3] = {1u, 2u, 3u};
    unsigned a = 5u;
    arr[a / 2u] = 9u;
    return arr[2];
}

verified unsigned false_quotient_leaves_the_element_written()
    ensures (result == 3u)
{
    unsigned arr[3] = {1u, 2u, 3u};
    unsigned a = 5u;
    arr[a / 2u] = 9u;
    return arr[2];
}

verified unsigned true_shift_selects_the_element_written()
    ensures (result == 1u + 9u + 3u)
{
    unsigned arr[3] = {1u, 2u, 3u};
    unsigned a = 3u;
    arr[a >> 1u] = 9u;
    return arr[0] + arr[1] + arr[2];
}

verified unsigned true_read_at_a_remainder()
    ensures (result == 3u)
{
    unsigned arr[3] = {1u, 2u, 3u};
    unsigned a = 5u;
    return arr[a % 3u];
}

verified unsigned false_read_at_a_remainder()
    ensures (result == 2u)
{
    unsigned arr[3] = {1u, 2u, 3u};
    unsigned a = 5u;
    return arr[a % 3u];
}

// The index is not known, only below the extent: one element changes.
verified unsigned true_unknown_index_changes_one_element(unsigned a)
    ensures (result == 1u || result == 9u)
{
    unsigned arr[3] = {1u, 2u, 3u};
    arr[a % 3u] = 9u;
    return arr[0];
}

verified unsigned false_unknown_index_spares_the_first_element(unsigned a)
    ensures (result == 1u)
{
    unsigned arr[3] = {1u, 2u, 3u};
    arr[a % 3u] = 9u;
    return arr[0];
}

verified unsigned true_unknown_index_keeps_the_sum_bounded(unsigned a)
    ensures (result <= 9u + 2u + 3u + 8u)
{
    unsigned arr[3] = {1u, 2u, 3u};
    arr[a % 3u] = 9u;
    return arr[0] + arr[1] + arr[2];
}

// A remainder by the extent is always inside it; by more than the extent it
// is not.
verified unsigned false_remainder_past_the_extent(unsigned a)
    ensures (true)
{
    unsigned arr[3] = {1u, 2u, 3u};
    arr[a % 4u] = 9u;
    return arr[0];
}

verified unsigned true_two_writes_at_computed_indices()
    ensures (result == 7u + 2u + 9u)
{
    unsigned arr[3] = {1u, 2u, 3u};
    unsigned a = 6u;
    arr[a % 3u] = 7u;
    arr[a / 3u] = 9u;
    return arr[0] + arr[1] + arr[2];
}

verified unsigned false_two_writes_at_computed_indices()
    ensures (result == 7u + 9u + 3u)
{
    unsigned arr[3] = {1u, 2u, 3u};
    unsigned a = 6u;
    arr[a % 3u] = 7u;
    arr[a / 3u] = 9u;
    return arr[0] + arr[1] + arr[2];
}
