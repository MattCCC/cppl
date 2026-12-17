// SPEC: 12.9, 12.10, 17.3, REFINEOBL-002, REFINE-019, REFINE-055, REFINE-060, REFINE-061, VERIFIED-038
// The refused twins of `../refined_references.cpp`: a write that leaves an
// object outside the refinement its type states of it whole, however the body
// reaches it and whatever a later write restores, a write that may reach one
// through another name, and an order supposed of what only a pointer names.
struct Pair {
    unsigned lo;
    unsigned hi;
};

type Ordered = Pair where (self.lo <= self.hi);

struct Cells {
    Pair cells[2];
};

type Led = Cells where (self.cells[0].lo == 0u);

verified void inverted(Ordered& o) ensures (o.hi == 0u)
{
    o.hi = 0u;
}

verified void restored(Ordered& o) ensures (o.lo == 5u && o.hi == 5u)
{
    o.lo = 5u;
    o.hi = 5u;
}

// `r` may be what `o.hi` is.
verified void through_another_name(Ordered& o, unsigned& r)
    ensures (r == 0u)
{
    r = 0u;
}

verified void pointee_inverted(Ordered* p)
    expects (readable(p) && writable(p))
{
    p->hi = 0u;
}

// A pointer to a refined type is no evidence of what it designates.
verified bool pointee_supposed(Ordered* p)
    expects (readable(p))
    ensures (result)
{
    return p->lo <= p->hi;
}

verified void element_inverted(unsigned i, unsigned x)
    expects (i < 2u && x < 100u)
{
    Ordered held[2] = {{x, x}, {1u, x + 1u}};
    held[i].hi = 0u;
}

// The element written may be the first one.
verified unsigned element_kept(unsigned i, unsigned x)
    expects (i < 2u && x < 100u)
    ensures (result == x)
{
    Ordered held[2] = {{x, x}, {1u, x + 1u}};
    held[i].lo = 0u;
    return held[0].lo;
}

verified void each_inverted(unsigned x)
    expects (x < 100u)
{
    Ordered held[2] = {{x, x}, {1u, x + 1u}};
    for (Ordered& o : held) {
        o.hi = 0u;
    }
}

// What encloses the array owes its own refinement of the element written.
verified void led(Led& r, unsigned i)
    expects (i < 2u)
{
    r.cells[i].lo = 1u;
}

// SPEC: REFINE-055, REFINE-060, REFINEOBL-002
// The element's predicate belongs to the array even through a base reference.
verified void by_alias(Ordered (&rows)[2], unsigned i)
    expects (i < 2u)
{
    Pair& row = rows[i];
    row.hi = 0u;
}

using Rows = Ordered[2];
verified void by_array_alias(Rows& rows)
    ensures (true)
{
    rows[0].hi = 0u;
}

using RowsRef = Ordered (&)[2];
verified void by_reference_alias(RowsRef rows)
    ensures (true)
{
    rows[1].hi = 0u;
}

verified void nested(Ordered (&rows)[2][3], unsigned i)
    expects (i < 2u)
{
    rows[i][1].hi = 0u;
}

verified void clear_high(Pair& row)
    ensures (row.hi == 0u && row.lo == old(row.lo))
{
    row.hi = 0u;
}

verified void after_call(Ordered (&rows)[2], unsigned i)
    expects (i < 2u)
{
    Pair& row = rows[i];
    clear_high(row);
}

type Positive = unsigned where (self != 0u);

verified void zero(Positive (&cells)[2], unsigned i)
    expects (i < 2u)
{
    cells[i] = 0u;
}

verified void read_rows(Ordered (&rows)[2])
    ensures (true)
{
}

verified void bad_argument()
    ensures (true)
{
    Pair rows[2] = {{1u, 3u}, {4u, 2u}};
    read_rows(rows);
}

int main() {
    return 0;
}
