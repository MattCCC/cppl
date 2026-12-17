// SPEC: 12.9, 12.10, 17.3, REFINEOBL-002, REFINE-055, REFINE-060, VERIFIED-038, STORAGE-005
// Writes of part of an object whose type states a refinement of it whole,
// where the body reaches the object through a reference parameter, through a
// pointer, as an element an index selects and as the element a range-based
// `for` is at: each write owes the refinement of what it leaves. An object a
// reference designates holds it where the function is entered, and an element
// of a local holds it whichever element it is, so a body may rely on it there.
// The refused twins are `negative/refined_references_claims.cpp`.
#include <cstdio>

struct Pair {
    unsigned lo;
    unsigned hi;

    verified void reset()
        ensures (lo == 0u && hi == old(hi))
    {
        lo = 0u;
    }
};

type Ordered = Pair where (self.lo <= self.hi);

// CLASS-021. A base write leaves the derived object's refined member intact.
struct Plain {
    unsigned tag;
};

struct Marked : Plain {
    Ordered range;
};

verified void set_tag(Plain& plain, unsigned value)
    ensures (plain.tag == value)
{
    plain.tag = value;
}

verified void marked_whole(Marked& marked)
    ensures (marked.tag == 5u && marked.range.lo == old(marked.range.lo) &&
             marked.range.hi == old(marked.range.hi))
{
    set_tag(marked, 5u);
}

struct Table {
    Ordered rows[2];
    unsigned tag;
};

verified void lowered(Ordered& o)
    ensures (o.lo == 0u && o.hi == old(o.hi))
{
    o.lo = 0u;
}

verified void raised(Ordered& o)
    expects (o.hi < 1000u)
    ensures (o.lo == old(o.lo) && o.hi == old(o.hi) + 1u)
{
    ++o.hi;
}

verified unsigned gap(const Ordered& o)
    ensures (result == o.hi - o.lo)
{
    return o.hi - o.lo;
}

// Each call owes the order of what it is handed and supposes it of what it is
// left with.
verified unsigned updated(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    Ordered o{x, x};
    raised(o);
    lowered(o);
    return gap(o);
}

// The object is replaced whole, then written by parts.
verified void replaced(Ordered& o, unsigned v)
    expects (v < 100u)
    ensures (o.lo == v && o.hi == v + 2u)
{
    o = Pair{v, v + 1u};
    o.hi = v + 2u;
}

// Nothing is known of what a pointer designates until the body tests it.
verified unsigned stretched(Ordered* p, unsigned v)
    expects (readable(p) && writable(p))
    ensures (result >= v)
{
    if (p->lo <= v && p->hi < v) {
        p->hi = v;
        return p->hi;
    }
    p->reset();
    p->lo = 0u;
    return v;
}

// The other elements keep the order they had.
verified unsigned lowered_at(unsigned i, unsigned x)
    expects (i < 3u && x < 100u)
    ensures (result == 0u)
{
    Ordered held[3] = {{x, x}, {1u, x + 1u}, {2u, x + 2u}};
    held[i].lo = 0u;
    lowered(held[i]);
    return held[i].lo;
}

// Every element holds the order, so the one selected does.
verified bool ordered_at(unsigned i, unsigned x)
    expects (i < 2u && x < 100u)
    ensures (result)
{
    Ordered held[2] = {{x, x + 1u}, {0u, x}};
    return held[i].lo <= held[i].hi;
}

verified void row_lowered(Table& table, unsigned i)
    expects (i < 2u)
    ensures (table.tag == old(table.tag))
{
    table.rows[i].lo = 0u;
}

verified bool each_ordered(unsigned x)
    expects (x < 100u)
    ensures (result)
{
    Ordered held[3] = {{x, x}, {1u, x + 1u}, {2u, x + 2u}};
    for (Ordered& o : held) {
        o.lo = 0u;
    }
    bool all = true;
    for (const Ordered& o : held)
        invariant (all)
    {
        if (o.hi < o.lo) {
            all = false;
        }
    }
    return all;
}

// A refined object is constructed and written only in a verified body.
// The driver receives ordinary values to print.
struct Result {
    unsigned first;
    unsigned second;
    unsigned third;
};

verified Result changed_pair()
    ensures (result.first == 7u && result.second == 9u && result.third == 5u)
{
    Ordered pair{1u, 2u};
    replaced(pair, 7u);
    const unsigned change = updated(4u);
    return Result{pair.lo, pair.hi, change};
}

verified Result changed_table()
    ensures (result.third == 9u)
{
    Table table{{{1u, 2u}, {3u, 4u}}, 9u};
    row_lowered(table, 1u);
    return Result{table.rows[0].lo, table.rows[1].lo, table.tag};
}

// SPEC: REFINE-055, REFINE-060, REFINEOBL-002
verified void lower_one(Ordered (&rows)[2], unsigned i)
    expects (i < 2u)
    ensures (true)
{
    Pair& row = rows[i];
    row.lo = 0u;
}

verified unsigned lower_second()
    ensures (true)
{
    Ordered rows[2] = {{1u, 3u}, {2u, 5u}};
    lower_one(rows, 1u);
    return rows[1].lo;
}

int main() {
    const Result changed = changed_pair();
    Pair pair{changed.first, changed.second};
    std::printf("%u %u %u\n", pair.lo, pair.hi, changed.third);
    const unsigned stretch = stretched(&pair, 12u);
    std::printf("%u %u %u\n", stretch, pair.lo, pair.hi);
    std::printf("%u %d %d\n", lowered_at(2u, 5u), ordered_at(1u, 6u) ? 1 : 0, each_ordered(3u) ? 1 : 0);
    const Result table = changed_table();
    std::printf("%u %u %u\n", table.first, table.second, table.third);
    return lower_second() == 0u ? 0 : 1;
}
