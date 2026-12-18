// SPEC: 12.9, 12.10, STORAGE-005, STORAGE-010, VERIFIED-038
// A reference bound to an element selected at a term, or to what a pointer
// designates, names the storage selected where it was bound, whatever is
// written to the index afterwards: a write through either name is read through
// both. Every claim here is proven; `negative/selected_references_claims.cpp`
// claims what the element at another index holds, leaves an index unbounded
// and reaches a pointee without its capability.
#include <cstddef>
#include <cstdio>

struct Item {
    unsigned count;
    unsigned weight;

    verified void raise(unsigned amount)
        ensures (count == amount && weight == old(weight))
    {
        count = amount;
    }
};

verified void bump(Item& item)
    ensures (item.count == old(item.count) + 1u && item.weight == old(item.weight))
{
    item.count += 1u;
}

verified unsigned through_element(unsigned i, unsigned v)
    expects (i < 3u)
    ensures (result == v)
{
    Item items[3] = {{1u, 2u}, {3u, 4u}, {5u, 6u}};
    Item& item = items[i];
    item.count = v;
    return items[i].count;
}

verified unsigned index_moved(unsigned i, unsigned v)
    expects (i < 3u)
    ensures (result == v)
{
    Item items[3] = {{1u, 2u}, {3u, 4u}, {5u, 6u}};
    Item& item = items[i];
    item.count = v;
    i = 0u;
    return item.count;
}

verified unsigned scalar_element(unsigned i, unsigned v)
    expects (i < 3u)
    ensures (result == v)
{
    unsigned cells[3] = {1u, 2u, 3u};
    unsigned& cell = cells[i];
    cell = v;
    return cells[i];
}

verified unsigned row_element(unsigned i, unsigned j, unsigned v)
    expects (i < 2u && j < 3u)
    ensures (result == v)
{
    unsigned table[2][3] = {{1u, 2u, 3u}, {4u, 5u, 6u}};
    unsigned (&line)[3] = table[i];
    line[j] = v;
    return line[j];
}

verified unsigned handed_on(unsigned i, unsigned v)
    expects (i < 3u)
    ensures (result == v + 1u)
{
    Item items[3] = {{1u, 2u}, {3u, 4u}, {5u, 6u}};
    Item& item = items[i];
    item.count = v;
    bump(item);
    return item.count;
}

verified unsigned copied(unsigned i, unsigned v)
    expects (i < 3u)
    ensures (result == v)
{
    Item items[3] = {{1u, 2u}, {3u, 4u}, {5u, 6u}};
    Item& item = items[i];
    item.weight = v;
    const Item copy = item;
    item.weight = 0u;
    return copy.weight;
}

verified unsigned pointee(Item* p, unsigned v)
    expects (readable(p) && writable(p))
    ensures (result == v)
{
    Item& item = *p;
    item.count = v;
    return p->count;
}

verified unsigned scalar_member(Item* p, unsigned v)
    expects (readable(p) && writable(p))
    ensures (result == v)
{
    unsigned& count = p->count;
    count = v;
    return p->count;
}

// Storage the contract lets the body write alone may be bound and written.
verified void written_only(unsigned* p, unsigned v)
    expects (writable(p))
{
    unsigned& out = *p;
    out = v;
}

verified unsigned region_element(Item* items, std::size_t n, std::size_t i, unsigned v)
    expects (readable(items, n) && writable(items, n) && i < n)
    ensures (result == v)
{
    Item& item = items[i];
    item.raise(v);
    return item.count;
}

verified void cleared(Item* items, std::size_t n)
    expects (readable(items, n) && writable(items, n))
{
    for (std::size_t i = 0; i < n; ++i)
        invariant (i <= n)
        decreases (n - i)
    {
        Item& item = items[i];
        item.count = 0u;
    }
}

int main() {
    std::printf("%u %u %u %u %u %u\n", through_element(1u, 11u), index_moved(2u, 12u), scalar_element(0u, 13u),
                row_element(1u, 2u, 14u), handed_on(2u, 15u), copied(1u, 17u));
    Item items[2] = {{1u, 2u}, {3u, 4u}};
    const unsigned first = pointee(&items[0], 18u);
    const unsigned second = scalar_member(&items[1], 19u);
    std::printf("%u %u %u %u\n", first, second, items[0].count, items[1].count);
    const unsigned raised = region_element(items, 2u, 1u, 20u);
    written_only(&items[0].weight, 21u);
    std::printf("%u %u %u\n", raised, items[1].count, items[0].weight);
    cleared(items, 2u);
    std::printf("%u %u %u\n", items[0].count, items[1].count, items[1].weight);
    return 0;
}
