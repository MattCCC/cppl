// An array holds as many elements as it says. Those a braced list leaves out are
// zero, a row of a table is an array itself, and one of a class is copied with
// the class.
//
// SPEC: STORAGE-004, STORAGE-005, CONSTRUCT-055, CONSTRUCT-111, DEFINEDBEHAVIOR-006

namespace arrays {

struct Table {
    unsigned cells[2][3];
};

struct Row {
    unsigned cells[3];
};

verified unsigned true_rest_is_zero()
    ensures (result == 1u)
{
    const unsigned a[4] = {1u};
    return a[0] + a[1] + a[2] + a[3];
}

verified unsigned false_rest_repeats_the_first()
    ensures (result == 4u)
{
    const unsigned a[4] = {1u};
    return a[0] + a[1] + a[2] + a[3];
}

verified unsigned true_row_and_column()
    ensures (result == 6u)
{
    const unsigned a[2][3] = {{1u, 2u, 3u}, {4u, 5u, 6u}};
    return a[1][2];
}

verified unsigned false_column_and_row()
    ensures (result == 6u)
{
    const unsigned a[3][2] = {{1u, 2u}, {3u, 4u}, {5u, 6u}};
    return a[1][1];
}

// Past the end of a row is past an array, though the table goes on.
verified unsigned false_row_runs_into_the_next()
    ensures (result == 4u)
{
    const unsigned a[2][3] = {{1u, 2u, 3u}, {4u, 5u, 6u}};
    const unsigned column = 3u;
    return a[0][column];
}

verified unsigned true_reads_any_cell(const Table& t, unsigned row, unsigned column)
    expects (row < 2u && column < 3u)
    ensures (result == t.cells[row][column])
{
    return t.cells[row][column];
}

verified unsigned false_bounds_exchanged(const Table& t, unsigned row, unsigned column)
    expects (row < 3u && column < 2u)
    ensures (result == t.cells[row][column])
{
    return t.cells[row][column];
}

verified void true_writes_one_cell(Row& r, unsigned i, unsigned j)
    expects (i < 3u && j < 3u && i != j)
    ensures (r.cells[i] == 7u && r.cells[j] == old(r.cells[j]))
{
    r.cells[i] = 7u;
}

verified void false_writes_one_cell_of_two(Row& r, unsigned i, unsigned j)
    expects (i < 3u && j < 3u)
    ensures (r.cells[i] == 7u && r.cells[j] == old(r.cells[j]))
{
    r.cells[i] = 7u;
}

verified unsigned true_copied_with_its_class(Row r)
    ensures (result == r.cells[1])
{
    Row copy = r;
    copy.cells[0] = 0u;
    r.cells[2] = copy.cells[1];
    return copy.cells[1];
}

verified unsigned true_fills(unsigned (&a)[3])
    ensures (result == 3u && a[0] == 1u && a[1] == 1u && a[2] == 1u)
{
    a[0] = 1u;
    a[1] = 1u;
    a[2] = 1u;
    return a[0] + a[1] + a[2];
}

verified unsigned true_exchanges_two(unsigned (&a)[3], unsigned i, unsigned j)
    expects (i < 3u && j < 3u)
    ensures (result == old(a[i]) && a[i] == old(a[j]) && a[j] == old(a[i]))
{
    const unsigned kept = a[i];
    a[i] = a[j];
    a[j] = kept;
    return kept;
}

verified unsigned true_iterates_over_all()
    ensures (result <= 3u)
{
    const unsigned a[3] = {1u, 0u, 1u};
    unsigned ones = 0u;
    for (unsigned i = 0u; i < 3u; ++i)
        invariant (i <= 3u && ones <= i)
    {
        if (a[i] == 1u) {
            ones += 1u;
        }
    }
    return ones;
}

verified unsigned false_iterates_one_too_far()
    ensures (result <= 4u)
{
    const unsigned a[3] = {1u, 0u, 1u};
    unsigned ones = 0u;
    for (unsigned i = 0u; i <= 3u; ++i)
        invariant (i <= 4u && ones <= i)
    {
        if (a[i] == 1u) {
            ones += 1u;
        }
    }
    return ones;
}

} // namespace arrays
