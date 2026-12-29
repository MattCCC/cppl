// SPEC: ARITH-006, DEFINEDBEHAVIOR-010, CLASS-010
// Elements of arrays of arrays and of records, selected by variables: a write
// reaches the element it names and leaves every other one as it was.

struct Cell {
    unsigned x;
    unsigned y;
};

verified unsigned true_two_dimensions_written_row()
    ensures (result == 9u + 4u)
{
    unsigned grid[2][2] = {{1u, 2u}, {3u, 4u}};
    unsigned i = 1u;
    unsigned j = 0u;
    grid[i][j] = 9u;
    return grid[1][0] + grid[1][1];
}

verified unsigned true_two_dimensions_other_row()
    ensures (result == 3u)
{
    unsigned grid[2][2] = {{1u, 2u}, {3u, 4u}};
    unsigned i = 1u;
    unsigned j = 0u;
    grid[i][j] = 9u;
    return grid[0][0] + grid[0][1];
}

verified unsigned false_two_dimensions_transposed()
    ensures (result == 9u)
{
    unsigned grid[2][2] = {{1u, 2u}, {3u, 4u}};
    unsigned i = 1u;
    unsigned j = 0u;
    grid[i][j] = 9u;
    return grid[0][1];
}

verified unsigned true_member_of_a_record_in_an_array()
    ensures (result == 7u + 2u)
{
    Cell cells[2] = {{1u, 2u}, {3u, 4u}};
    unsigned i = 0u;
    cells[i].x = 7u;
    return cells[0].x + cells[0].y;
}

verified unsigned true_other_record_in_the_array()
    ensures (result == 7u)
{
    Cell cells[2] = {{1u, 2u}, {3u, 4u}};
    unsigned i = 0u;
    cells[i].x = 7u;
    return cells[1].x + cells[1].y;
}

verified unsigned false_other_member_of_the_record()
    ensures (result == 7u)
{
    Cell cells[2] = {{1u, 2u}, {3u, 4u}};
    unsigned i = 0u;
    cells[i].x = 7u;
    return cells[0].y;
}

verified unsigned true_reference_to_an_element()
    ensures (result == 8u)
{
    unsigned arr[3] = {1u, 2u, 3u};
    unsigned i = 1u;
    unsigned& r = arr[i];
    r = 8u;
    return arr[1];
}

verified unsigned false_reference_to_an_element_writes_another()
    ensures (result == 8u)
{
    unsigned arr[3] = {1u, 2u, 3u};
    unsigned i = 1u;
    unsigned& r = arr[i];
    r = 8u;
    return arr[2];
}

// Two unknown indices, which may be one element.
verified unsigned true_swap_keeps_the_sum(unsigned i, unsigned j)
    expects (i < 3u && j < 3u)
    ensures (result == 6u)
{
    unsigned arr[3] = {1u, 2u, 3u};
    const unsigned held = arr[i];
    arr[i] = arr[j];
    arr[j] = held;
    return arr[0] + arr[1] + arr[2];
}

verified unsigned false_swap_keeps_the_first(unsigned i, unsigned j)
    expects (i < 3u && j < 3u)
    ensures (result == 1u)
{
    unsigned arr[3] = {1u, 2u, 3u};
    const unsigned held = arr[i];
    arr[i] = arr[j];
    arr[j] = held;
    return arr[0];
}

verified unsigned true_loop_writes_the_first_element()
    ensures (result == 5u)
{
    unsigned arr[4] = {0u, 0u, 0u, 0u};
    unsigned i = 0u;
    while (i < 4u)
        invariant (i <= 4u && (i == 0u || arr[0] == 5u))
        decreases (4u - i)
    {
        arr[i] = 5u;
        ++i;
    }
    return arr[0];
}

verified unsigned false_loop_invariant_says_too_much()
    ensures (result == 5u)
{
    unsigned arr[4] = {0u, 0u, 0u, 0u};
    unsigned i = 0u;
    while (i < 4u)
        invariant (i <= 4u && arr[0] == 5u)
        decreases (4u - i)
    {
        arr[i] = 5u;
        ++i;
    }
    return arr[0];
}

verified unsigned true_narrow_index()
    ensures (result == 9u)
{
    unsigned arr[3] = {1u, 2u, 3u};
    unsigned char c = 2;
    arr[c] = 9u;
    return arr[2];
}

verified unsigned true_one_flag_is_set(unsigned i)
    expects (i < 2u)
    ensures (result == 1u)
{
    bool flags[2] = {false, false};
    flags[i] = true;
    return (flags[0] ? 1u : 0u) + (flags[1] ? 1u : 0u);
}

verified unsigned false_both_flags_are_set(unsigned i)
    expects (i < 2u)
    ensures (result == 2u)
{
    bool flags[2] = {false, false};
    flags[i] = true;
    return (flags[0] ? 1u : 0u) + (flags[1] ? 1u : 0u);
}

verified unsigned true_increment_at_an_unknown_index(unsigned i)
    expects (i < 3u)
    ensures (result == 7u)
{
    unsigned arr[3] = {1u, 2u, 3u};
    ++arr[i];
    return arr[0] + arr[1] + arr[2];
}

verified unsigned true_compound_assignment_at_an_unknown_index(unsigned i)
    expects (i < 3u)
    ensures (result == 6u + 10u)
{
    unsigned arr[3] = {1u, 2u, 3u};
    arr[i] += 10u;
    return arr[0] + arr[1] + arr[2];
}

verified unsigned false_compound_assignment_at_an_unknown_index(unsigned i)
    expects (i < 3u)
    ensures (result == 6u + 20u)
{
    unsigned arr[3] = {1u, 2u, 3u};
    arr[i] += 10u;
    return arr[0] + arr[1] + arr[2];
}

verified unsigned false_index_at_the_extent(unsigned i)
    expects (i <= 3u)
    ensures (true)
{
    unsigned arr[3] = {1u, 2u, 3u};
    arr[i] = 0u;
    return arr[0];
}
