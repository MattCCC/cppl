// A subscript whose index is computed by a call that writes what it is
// handed (C++17 [expr.sub]): the object is evaluated before the index, the
// call's writes take effect before the element is selected, and the element
// read or written is the one at the value the call returned, which owes its
// bound there. A read at an index only the call's contract describes is any
// element value of the element type, so what it yields is what that type
// states.

#include <array>

type Small = unsigned where (self < 10u);

verified unsigned next_index(unsigned& i)
    expects (i < 2u)
    ensures (i == old(i) + 1u && result == old(i))
{
    const unsigned was = i;
    ++i;
    return was;
}

verified unsigned read_element(unsigned x)
    expects (x < 10u)
    ensures (result < 10u)
{
    Small values[3] = {x, 0u, 0u};
    unsigned i = 0u;
    return values[next_index(i)];
}

verified unsigned read_then(unsigned x)
    expects (x < 10u)
    ensures (result >= 1u && result < 11u)
{
    Small values[3] = {x, 0u, 0u};
    unsigned i = 0u;
    const unsigned first = values[next_index(i)];
    return first + i;
}

verified unsigned write_element(unsigned x)
    expects (x < 10u)
    ensures (result == 2u)
{
    unsigned values[3] = {0u, 0u, 0u};
    unsigned i = 1u;
    values[next_index(i)] = x;
    return i;
}

verified unsigned compound(unsigned x)
    expects (x < 10u)
    ensures (result == 1u)
{
    unsigned values[3] = {0u, 0u, 0u};
    unsigned i = 0u;
    values[next_index(i)] += x;
    return i;
}

verified unsigned standard_read(unsigned x)
    expects (x < 10u)
    ensures (result == 2u)
{
    std::array<unsigned, 3> values = {x, 0u, 0u};
    unsigned i = 1u;
    const unsigned seen = values[next_index(i)];
    return seen < 10u ? i : i;
}

verified unsigned standard_write(unsigned x)
    expects (x < 10u)
    ensures (result == 1u)
{
    std::array<unsigned, 3> values = {0u, 0u, 0u};
    unsigned i = 0u;
    values[next_index(i)] = x;
    return i;
}

// A call advancing a struct it is handed: each member it writes holds, after
// the step, the value the call's contract gives it.
struct Cursor {
    unsigned at;
    unsigned seen;
};

verified unsigned advance(Cursor& c)
    expects (c.at < 2u && c.seen < 10u)
    ensures (c.at == old(c.at) + 1u && c.seen == old(c.seen) + 1u && result == old(c.at))
{
    const unsigned was = c.at;
    c.at = c.at + 1u;
    c.seen = c.seen + 1u;
    return was;
}

verified unsigned cursor_read(unsigned x)
    expects (x < 10u)
    ensures (result == 3u)
{
    unsigned values[3] = {x, 0u, 0u};
    Cursor c{1u, 0u};
    const unsigned seen = values[advance(c)];
    return seen < 10u ? c.at + c.seen : c.at + c.seen;
}

verified unsigned cursor_write(unsigned x)
    expects (x < 10u)
    ensures (result == 1u)
{
    unsigned values[3] = {0u, 0u, 0u};
    Cursor c{0u, 0u};
    values[advance(c)] = x;
    return c.at;
}

#include <cstdio>

int main() {
    std::printf("%u %u %u %u %u %u %u %u\n", read_element(4u), read_then(4u), write_element(4u), compound(4u),
                standard_read(4u), standard_write(4u), cursor_read(4u), cursor_write(4u));
    return 0;
}
