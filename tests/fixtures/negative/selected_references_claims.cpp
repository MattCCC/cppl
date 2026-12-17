// SPEC: 12.9, 12.10, STORAGE-005, STORAGE-010, VERIFIED-038, VERIFIED-043, UNSAFE-003
// The refused twins of `../selected_references.cpp`: the element an index
// selects after it was written is not the one a reference bound before names,
// a binding owes its index the bound, and what a pointer designates is reached
// through a reference only under the capability each access needs, held where
// the access stands, and an unsafe block that names a reference may write the
// element it is bound to.
#include <cstddef>

struct Item {
    unsigned count;
    unsigned weight;
};

verified unsigned index_followed(unsigned i, unsigned v)
    expects (i < 3u)
    ensures (result == v)
{
    Item items[3] = {{1u, 2u}, {3u, 4u}, {5u, 6u}};
    Item& item = items[i];
    item.count = v;
    i = 0u;
    return items[i].count;
}

verified unsigned stale_element(unsigned i, unsigned v)
    expects (i < 3u)
    ensures (result == 1u)
{
    unsigned cells[3] = {1u, 2u, 3u};
    unsigned& cell = cells[i];
    cell = v;
    return cells[0];
}

// Different index expressions can select the same storage (STORAGE-010).
verified unsigned possible_alias(unsigned i, unsigned j, unsigned v)
    expects (i < 2u && j < 2u)
    ensures (result == 1u)
{
    Item items[2] = {{1u, 2u}, {1u, 3u}};
    Item& one = items[i];
    Item& other = items[j];
    other.count = v;
    return one.count;
}

verified unsigned stale_pointee(Item* p, unsigned v)
    expects (readable(p) && writable(p))
    ensures (result == 1u)
{
    Item& item = *p;
    item.count = 1u;
    p->count = v;
    return item.count;
}

verified void object_unbounded(unsigned i)
    ensures (true)
{
    Item items[3] = {{1u, 2u}, {3u, 4u}, {5u, 6u}};
    [[maybe_unused]] Item& item = items[i];
}

verified void scalar_unbounded(unsigned i)
    ensures (true)
{
    unsigned cells[3] = {1u, 2u, 3u};
    [[maybe_unused]] unsigned& cell = cells[i];
}

verified void region_unbounded(Item* items, std::size_t n, std::size_t i)
    expects (readable(items, n))
    ensures (true)
{
    [[maybe_unused]] const Item& item = items[i];
}

verified unsigned read_of_written(unsigned* p)
    expects (writable(p))
{
    unsigned& out = *p;
    return out;
}

verified void written_of_read(Item* p)
    expects (readable(p))
{
    Item& item = *p;
    item.count = 1u;
}

verified unsigned scalar_after_unsafe(unsigned* p)
    expects (readable(p))
{
    const unsigned& seen = *p;
    unsafe {
        delete p;
    }
    return seen;
}

verified unsigned object_after_unsafe(Item* p)
    expects (readable(p))
{
    const Item& seen = *p;
    unsafe {
        delete p;
    }
    return seen.count;
}

type Digit = unsigned where (self < 10u);

verified unsigned element_after_unsafe(unsigned i, unsigned j)
    expects (i < 3u && j < 3u)
    ensures (result < 10u)
{
    Digit cells[3] = {1u, 2u, 3u};
    Digit& cell = cells[i];
    unsafe {
        cell = 50u;
    }
    return cells[j];
}

int main() {
    return 0;
}
