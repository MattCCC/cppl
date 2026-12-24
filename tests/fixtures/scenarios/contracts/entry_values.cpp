// `old(e)` is the value `e` had when the function was entered, whatever the
// body writes since, and it may stand wherever a value of its type may: as an
// index, inside a larger expression and beside the value at the end.
//
// SPEC: CONTRACT-002, CONTRACT-019, STORAGE-011

namespace entry_values {

struct Counter {
    unsigned count;
    unsigned steps;
};

struct Cursor {
    unsigned cells[4];
    unsigned at;
};

// The index as it was: the body moves on after the write.
verified void true_writes_where_it_started(Cursor& c)
    expects (c.at < 3u && c.cells[c.at] < 100u)
    ensures (c.cells[old(c.at)] == old(c.cells[c.at]) + 1u && c.at == old(c.at) + 1u)
{
    c.cells[c.at] = c.cells[c.at] + 1u;
    c.at = c.at + 1u;
}

// The same claim about the index as it is now reads the next element.
verified void false_writes_where_it_ends(Cursor& c)
    expects (c.at < 3u && c.cells[c.at] < 100u)
    ensures (c.cells[c.at] == old(c.cells[c.at]) + 1u && c.at == old(c.at) + 1u)
{
    c.cells[c.at] = c.cells[c.at] + 1u;
    c.at = c.at + 1u;
}

// An index that is a parameter of its own may be one of the elements, and then
// moving it on writes the element again.
verified void false_index_may_be_an_element(unsigned (&a)[4], unsigned& i)
    expects (i < 3u && a[i] < 100u)
    ensures (a[old(i)] == old(a[i]) + 1u && i == old(i) + 1u)
{
    a[i] = a[i] + 1u;
    i = i + 1u;
}

verified void true_index_by_value(unsigned (&a)[4], unsigned i)
    expects (i < 3u && a[i] < 100u)
    ensures (a[old(i)] == old(a[i]) + 1u)
{
    a[i] = a[i] + 1u;
    i = i + 1u;
}

verified void true_index_never_written(unsigned (&a)[4], const unsigned& i)
    expects (i < 4u && a[i] < 100u)
    ensures (a[old(i)] == old(a[i]) + 1u)
{
    a[i] = a[i] + 1u;
}

// An entry value of each of two: true also where both name one object.
verified void true_exchanges(unsigned& x, unsigned& y)
    ensures (x == old(y) && y == old(x))
{
    const unsigned kept = x;
    x = y;
    y = kept;
}

verified void false_loses_one_of_them(unsigned& x, unsigned& y)
    ensures (x == old(y) && y == old(x))
{
    x = y;
    y = x;
}

verified void true_difference_of_entry_values(unsigned& x, unsigned y)
    expects (x >= y)
    ensures (x == old(x) - y)
{
    x -= y;
}

// `old` of a whole expression is not the expression of the values now.
verified void true_old_of_a_sum(Counter& c)
    expects (c.count < 1000u && c.steps < 1000u)
    ensures (c.count == old(c.count + c.steps) && c.steps == 0u)
{
    c.count += c.steps;
    c.steps = 0u;
}

verified void false_old_of_one_part_of_the_sum(Counter& c)
    expects (c.count < 1000u && c.steps < 1000u)
    ensures (c.count == old(c.count) + c.steps && c.steps == 0u)
{
    c.count += c.steps;
    c.steps = 0u;
}

// Written back at the end: the entry value is the present one again.
verified void true_restores(unsigned& x)
    expects (x < 1000u)
    ensures (x == old(x))
{
    x += 7u;
    x -= 7u;
}

verified void false_restores_only_on_one_path(unsigned& x)
    expects (x < 1000u)
    ensures (x == old(x))
{
    x += 7u;
    if (x > 10u) {
        x -= 7u;
    }
}

// Of a member, and of a member that the body leaves alone.
verified void true_counts_one_step(Counter& c)
    expects (c.count < 1000u)
    ensures (c.count == old(c.count) + 1u && c.steps == old(c.steps))
{
    c.count += 1u;
}

verified void false_other_member_unchanged(Counter& c)
    expects (c.count < 1000u && c.steps < 1000u)
    ensures (c.count == old(c.count) + 1u && c.steps == old(c.steps))
{
    c.count += 1u;
    c.steps += 1u;
}

// Of a parameter passed by value: its value now is the one it was given only
// where the body does not write it.
verified unsigned true_value_parameter(unsigned n)
    expects (n < 1000u)
    ensures (result == old(n) + 1u)
{
    n += 1u;
    return n;
}

// Through two calls: each `old` belongs to its own call.
verified void true_twice(Cursor& c)
    expects (c.at < 2u && c.cells[c.at] < 100u && c.cells[c.at + 1u] < 100u)
    ensures (c.at == old(c.at) + 2u)
{
    true_writes_where_it_started(c);
    c.cells[c.at] = 0u;
    true_writes_where_it_started(c);
}

} // namespace entry_values
