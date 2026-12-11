// A subscript's index computed by a call that writes what it is handed, where
// C++ does not fix the order: a read of what the call writes beside the
// subscript, two such subscripts in one expression, and an object that names
// what the call writes, formed here after the call though C++ evaluates it
// first. Before C++17 the object and the index are unsequenced, so even a
// subscript alone is refused there.

#include <array>

verified unsigned next_index(unsigned& i)
    expects (i < 2u)
    ensures (i == old(i) + 1u && result == old(i))
{
    const unsigned was = i;
    ++i;
    return was;
}

verified unsigned cleared(std::array<unsigned, 3>& values)
    ensures (result == 0u)
{
    values[0] = 1u;
    return 0u;
}

verified unsigned read_beside(unsigned x)
    expects (x < 10u)
    ensures (result < 20u)
{
    unsigned values[3] = {x, 0u, 0u};
    unsigned i = 0u;
    return values[next_index(i)] + i;
}

verified unsigned twice(unsigned x)
    expects (x < 10u)
    ensures (result < 20u)
{
    unsigned values[3] = {x, 0u, 0u};
    unsigned i = 0u;
    return values[next_index(i)] + values[next_index(i)];
}

verified unsigned object_written(unsigned x)
    expects (x < 10u)
    ensures (result < 10u)
{
    std::array<unsigned, 3> values = {x, 0u, 0u};
    return values[cleared(values)];
}

verified unsigned before_17(unsigned x)
    expects (x < 10u)
    ensures (result == 1u)
{
    unsigned values[3] = {0u, 0u, 0u};
    unsigned i = 0u;
    values[next_index(i)] = x;
    return i;
}

int main() {
    return static_cast<int>(read_beside(1u) + twice(1u) + object_written(1u) + before_17(1u));
}
