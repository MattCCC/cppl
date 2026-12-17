// SPEC: STORAGE-005, STORAGE-010, VERIFIED-038, VERIFIED-043, CLASS-011, REFINEOBL-002
// The refused twins of `../selected_elements.cpp`: what an element selected at
// another term, at a constant position or before a write holds, an index no
// hypothesis bounds at each subscript, and a part of a refined object written
// through a pointer.
#include <cstddef>

struct Item {
    unsigned count;
    unsigned weight;

    verified unsigned total() const
        ensures (result == count + weight)
    {
        return count + weight;
    }
};

struct Row {
    unsigned values[4];
    unsigned tag;
};

type Ordered = Item where (self.count <= self.weight);

unsigned shared[3] = {1u, 2u, 3u};

verified unsigned other_term(unsigned i, unsigned j, unsigned v)
    expects (i < 3u && j < 3u)
    ensures (result == v)
{
    Item items[3] = {{1u, 2u}, {3u, 4u}, {5u, 6u}};
    items[i].count = v;
    return items[j].count;
}

verified unsigned stale_constant(unsigned i, unsigned v)
    expects (i < 3u)
    ensures (result == 3u)
{
    Item items[3] = {{1u, 2u}, {3u, 4u}, {5u, 6u}};
    items[i].count = v;
    return items[1].count;
}

verified unsigned stale_term(unsigned i)
    expects (i < 3u)
    ensures (result == 0u)
{
    Item items[3] = {{1u, 2u}, {3u, 4u}, {5u, 6u}};
    const unsigned seen = items[i].count;
    items[1].count = seen + 1u;
    return items[i].count - seen;
}

verified unsigned other_member(unsigned i, unsigned v)
    expects (i < 3u)
    ensures (result == v)
{
    Item items[3] = {{1u, 2u}, {3u, 4u}, {5u, 6u}};
    items[i].count = v;
    return items[i].weight;
}

verified unsigned live_copy(unsigned i, unsigned v)
    expects (i < 3u)
    ensures (result == v)
{
    Item items[3] = {{1u, 2u}, {3u, 4u}, {5u, 6u}};
    const Item copy = items[i];
    items[i].weight = v;
    return copy.weight;
}

verified unsigned other_row(unsigned i, unsigned j, unsigned v)
    expects (i < 2u && j < 3u)
    ensures (result == v)
{
    unsigned table[2][3] = {{1u, 2u, 3u}, {4u, 5u, 6u}};
    table[i][j] = v;
    return table[0][j];
}

verified unsigned row_past_end(unsigned i, unsigned j)
    expects (j < 3u)
    ensures (true)
{
    const unsigned table[2][3] = {{1u, 2u, 3u}, {4u, 5u, 6u}};
    return table[i][j];
}

verified unsigned column_past_end(unsigned i, unsigned j)
    expects (i < 2u)
    ensures (true)
{
    const unsigned table[2][3] = {{1u, 2u, 3u}, {4u, 5u, 6u}};
    return table[i][j];
}

verified unsigned call_past_end(unsigned i)
    ensures (true)
{
    const Item items[3] = {{1u, 2u}, {3u, 4u}, {5u, 6u}};
    return items[i].total();
}

verified unsigned member_past_end(Item* items, std::size_t n, std::size_t i)
    expects (readable(items, n))
    ensures (true)
{
    return items[i].count;
}

verified unsigned call_past_extent(Item* items, std::size_t n)
    expects (readable(items, n))
    ensures (true)
{
    return items[3].total();
}

verified unsigned call_on_one_object(Item* items)
    expects (readable(items))
    ensures (true)
{
    return items[3].total();
}

verified unsigned array_past_end(Row* row, std::size_t i)
    expects (readable(row))
    ensures (true)
{
    return row->values[i];
}

// `p->count` and `p[0].count` are one place.
verified unsigned one_storage(Item* p, std::size_t n, unsigned v)
    expects (readable(p, n) && writable(p, n) && n > 0u)
    ensures (result == 1u)
{
    p->count = 1u;
    p[0].count = v;
    return p->count;
}

verified void part_of_refined(Ordered* p)
    expects (readable(p) && writable(p))
    ensures (true)
{
    p->count = 5u;
}

verified void shared_element(unsigned i, unsigned v)
    expects (i < 3u)
    ensures (true)
{
    shared[i] = v;
}

// The index expression reads an array element that another access can change.
verified unsigned changed_order(unsigned* p, std::size_t n, unsigned v)
    expects (readable(p, n) && writable(p, n) && n > 1u)
    ensures (result == v)
{
    std::size_t order[2] = {1u, 0u};
    p[order[0]] = v;
    order[0] = 0u;
    return p[order[0]];
}

int main() {
    return 0;
}
