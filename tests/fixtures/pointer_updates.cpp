// SPEC: VERIFIED-038, ARITH-013, EXPR-018
// A compound assignment, an increment or a decrement of what a pointer
// designates reads the pointee and then writes it, under both capabilities the
// contract states, at one place.
#include <cstddef>

struct Gauge {
    unsigned level;
    unsigned step : 3;
};

verified bool bumped(unsigned* p)
    expects (readable(p) && writable(p))
    ensures (result)
{
    const unsigned before = *p;
    *p += 1u;
    return *p == before + 1u;
}

// Nothing read the pointee before the update formed its place.
verified unsigned cleared(unsigned* p)
    expects (readable(p) && writable(p))
    ensures (result == 0u)
{
    *p -= *p;
    return *p;
}

verified void incremented(unsigned* p)
    expects (readable(p) && writable(p))
{
    ++*p;
    (*p)++;
}

verified bool element(unsigned* p, std::size_t n, std::size_t i)
    expects (readable(p, n) && writable(p, n) && i < n)
    ensures (result)
{
    const unsigned before = p[i];
    p[i] += 1u;
    return p[i] == before + 1u;
}

verified void element_alone(unsigned* p, std::size_t n, std::size_t i)
    expects (readable(p, n) && writable(p, n) && i < n)
{
    p[i] += 1u;
    p[i]--;
    ++p[i];
}

// Each element is raised once, whatever the count.
verified void raise_all(unsigned* p, std::size_t n)
    expects (readable(p, n) && writable(p, n))
{
    for (std::size_t i = 0; i < n; ++i)
        invariant (i <= n)
        decreases (n - i)
    {
        p[i] += 1u;
    }
}

// A promoted pointee computes at `int` and owes the conversion back.
verified bool narrow(short* p)
    expects (readable(p) && writable(p))
    ensures (result)
{
    *p = 41;
    *p += 1;
    return *p == 42;
}

verified unsigned member(Gauge* gauge)
    expects (readable(gauge) && writable(gauge))
    ensures (result == 6u)
{
    gauge->level = 3u;
    gauge->level *= 2u;
    gauge->step = 2u;
    ++gauge->step;
    return gauge->level * (gauge->step - 2u);
}

// SPEC: MEM-003, DEFINEDBEHAVIOR-007, VERIFIED-043
verified bool offset_update(unsigned* p, std::size_t n, std::size_t i)
    expects (readable(p, n) && writable(p, n) && i < n)
    ensures (result)
{
    const unsigned before = p[i];
    *(p + i) += 1u;
    return *(i + p) == before + 1u && p[i] == before + 1u;
}

// SPEC: MEM-004, STORAGE-005. Binding captures the index before it changes.
verified unsigned offset_reference(unsigned* p, std::size_t n, std::size_t i, unsigned x)
    expects (readable(p, n) && writable(p, n) && i < n)
    ensures (result == x)
{
    unsigned& slot = *(p + i);
    i = 0;
    slot = x;
    return slot;
}

verified unsigned offset_array(unsigned x)
    ensures (result == x)
{
    unsigned values[2] = {0u, 0u};
    *(values + 1) = x;
    return *(1 + values);
}

int main() {
    if (offset_array(19u) != 19u) {
        return 7;
    }
    unsigned value = 6u;
    if (!bumped(&value) || value != 7u) {
        return 1;
    }
    incremented(&value);
    if (value != 9u || cleared(&value) != 0u || value != 0u) {
        return 2;
    }
    unsigned cells[3] = {1u, 2u, 0xFFFFFFFFu};
    unsigned ordinary[3] = {1u, 2u, 0xFFFFFFFFu};
    raise_all(cells, 3);
    for (unsigned& cell : ordinary) {
        cell += 1u;
    }
    if (!element(cells, 3, 1)) {
        return 3;
    }
    ordinary[1] += 1u;
    element_alone(cells, 3, 0);
    ordinary[0] += 1u;
    for (int i = 0; i < 3; ++i) {
        if (cells[i] != ordinary[i]) {
            return 4;
        }
    }
    if (!offset_update(cells, 3, 2) || cells[2] != 1u || cells[0] != ordinary[0]) {
        return 6;
    }
    if (offset_reference(cells, 3, 1, 23u) != 23u || cells[1] != 23u || cells[0] != ordinary[0]) {
        return 8;
    }
    short small = 0;
    Gauge gauge{0u, 0u};
    return narrow(&small) && small == 42 && member(&gauge) == 6u && gauge.step == 3u ? 0 : 5;
}
