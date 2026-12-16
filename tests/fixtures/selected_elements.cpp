// SPEC: STORAGE-005, STORAGE-010, VERIFIED-038, CLASS-011, REFINEOBL-002
// An element selected at a term is followed into its members, into the arrays
// it holds and whole: it is read, assigned, copied, handed on and has member
// functions called on it as an object at a constant position does, each
// subscript within the extent of the array it indexes. Every claim here is
// proven; `negative/selected_elements_claims.cpp` claims what another element,
// or the element before a write, would hold, and leaves an index unbounded.
#include <cstddef>
#include <cstdio>

struct Item {
    unsigned count;
    unsigned weight;

    verified unsigned total() const
        ensures (result == count + weight)
    {
        return count + weight;
    }

    verified void raise(unsigned amount)
        ensures (count == amount && weight == old(weight))
    {
        count = amount;
    }
};

struct Row {
    unsigned values[4];
    unsigned tag;
};

struct Shelf {
    Item items[2];
    unsigned floor;
};

verified void bump(Item& item)
    ensures (item.count == old(item.count) + 1u && item.weight == old(item.weight))
{
    item.count += 1u;
}

verified unsigned member(unsigned i, unsigned v)
    expects (i < 3u)
    ensures (result == v)
{
    Item items[3] = {{1u, 2u}, {3u, 4u}, {5u, 6u}};
    items[i].count = v;
    return items[i].count;
}

// A write of one member leaves the others of every element.
verified unsigned beside(unsigned i, unsigned v)
    expects (i < 3u)
    ensures (result == 4u)
{
    Item items[3] = {{1u, 2u}, {3u, 4u}, {5u, 6u}};
    items[i].count = v;
    return items[1].weight;
}

verified unsigned copied(unsigned i, unsigned v)
    expects (i < 3u)
    ensures (result == v)
{
    Item items[3] = {{1u, 2u}, {3u, 4u}, {5u, 6u}};
    items[i].weight = v;
    const Item copy = items[i];
    items[i].weight = 0u;
    return copy.weight;
}

verified unsigned assigned(unsigned i, Item item)
    expects (i < 3u)
    ensures (result == item.weight)
{
    Item items[3] = {{1u, 2u}, {3u, 4u}, {5u, 6u}};
    items[i] = item;
    return items[i].weight;
}

verified unsigned cell(unsigned i, unsigned j, unsigned v)
    expects (i < 2u && j < 3u)
    ensures (result == v)
{
    unsigned table[2][3] = {{1u, 2u, 3u}, {4u, 5u, 6u}};
    table[i][j] = v;
    return table[i][j];
}

verified unsigned nested(unsigned i, unsigned j, unsigned v)
    expects (i < 2u && j < 2u)
    ensures (result == v + 10u)
{
    Shelf shelves[2] = {{{{1u, 2u}, {3u, 4u}}, 5u}, {{{6u, 7u}, {8u, 9u}}, 10u}};
    shelves[i].items[j].count = v;
    return shelves[i].items[j].count + shelves[1].floor;
}

verified unsigned handed_on(unsigned i, unsigned v)
    expects (i < 3u)
    ensures (result == v + 1u)
{
    Item items[3] = {{1u, 2u}, {3u, 4u}, {5u, 6u}};
    items[i].count = v;
    bump(items[i]);
    return items[i].count;
}

verified unsigned called(unsigned i, unsigned v)
    expects (i < 3u)
    ensures (result == v)
{
    Item items[3] = {{1u, 2u}, {3u, 4u}, {5u, 6u}};
    items[i].raise(v);
    return items[i].count;
}

verified unsigned summed(unsigned i, Item item)
    expects (i < 3u)
    ensures (result == item.count + item.weight)
{
    Item items[3] = {{1u, 2u}, {3u, 4u}, {5u, 6u}};
    items[i] = item;
    return items[i].total();
}

// The index may itself be an element selected at a term.
verified unsigned through_index(unsigned i, unsigned v)
    expects (i < 3u)
    ensures (result == v)
{
    const unsigned order[3] = {2u, 0u, 1u};
    Item items[3] = {{1u, 2u}, {3u, 4u}, {5u, 6u}};
    if (order[i] < 3u) {
        items[order[i]].count = v;
        return items[order[i]].count;
    }
    return v;
}

verified unsigned updated_through_index(unsigned* p, std::size_t n, std::size_t i, unsigned v)
    expects (readable(p, n) && writable(p, n) && i < 2u)
    ensures (result == v + 1u)
{
    const std::size_t order[2] = {1u, 0u};
    if (order[i] < n) {
        p[order[i]] = v;
        p[order[i]] += 1u;
        return p[order[i]];
    }
    return v + 1u;
}

// The first write of an element gives it its value.
verified unsigned first_write(unsigned i, unsigned v)
    expects (i < 2u)
    ensures (result == v)
{
    Item items[2];
    items[i].count = v;
    return items[i].count;
}

verified unsigned in_region(Item* items, std::size_t n, std::size_t i, unsigned v)
    expects (readable(items, n) && writable(items, n) && i < n)
    ensures (result == v)
{
    items[i].count = v;
    return items[i].count;
}

verified unsigned called_in_region(Item* items, std::size_t n, std::size_t i, unsigned v)
    expects (readable(items, n) && writable(items, n) && i < n)
    ensures (result == v)
{
    items[i].raise(v);
    return items[i].count;
}

// The array inside the one object a pointer designates has its type's extent.
verified unsigned inside_pointee(Row* row, std::size_t i, unsigned v)
    expects (readable(row) && writable(row) && i < 4u)
    ensures (result == v)
{
    row->values[i] = v;
    return row->values[i];
}

verified bool by_value(Row row, unsigned i)
    expects (i < 4u)
    ensures (result)
{
    const unsigned seen = row.values[i];
    return row.values[i] == seen;
}

int main() {
    const Item item{20u, 30u};
    std::printf("%u %u %u %u %u %u\n", member(1u, 11u), beside(1u, 11u), copied(2u, 12u), assigned(0u, item),
                cell(1u, 2u, 13u), nested(1u, 0u, 14u));
    std::printf("%u %u %u %u %u\n", handed_on(2u, 15u), called(0u, 17u), summed(1u, item), through_index(0u, 18u),
                first_write(1u, 19u));
    Item items[2] = {{1u, 2u}, {3u, 4u}};
    const unsigned raised = in_region(items, 2u, 1u, 21u);
    const unsigned called = called_in_region(items, 2u, 0u, 22u);
    std::printf("%u %u %u %u %u %u\n", raised, called, items[0].count, items[0].weight, items[1].count,
                items[1].weight);
    Row row{{1u, 2u, 3u, 4u}, 5u};
    const unsigned inside = inside_pointee(&row, 3u, 23u);
    std::printf("%u %u %u %u %d\n", inside, row.values[2], row.values[3], row.tag, by_value(row, 3u) ? 1 : 0);
    unsigned cells[2] = {1u, 2u};
    const unsigned updated = updated_through_index(cells, 2u, 0u, 24u);
    std::printf("%u %u %u\n", updated, cells[0], cells[1]);
    return 0;
}
