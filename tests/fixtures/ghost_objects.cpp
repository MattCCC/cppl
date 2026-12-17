// SPEC: GHOST-001, GHOST-002
// Ghost state of every kind a value has: an object recorded whole before the
// program changes it, an enumeration, an array, an optional, a value read
// through a pointer, a container's length, and a ghost declared without a
// value, which is what C++ leaves such a local. None of it runs.
#include <cstddef>
#include <optional>
#include <vector>

enum class Phase : unsigned char { Idle, Counting, Done };

struct Span {
    unsigned low;
    unsigned high;
};

struct Reading {
    Span span;
    Phase phase;
};

struct Limits {
    unsigned floor = 2u;
    unsigned ceiling = 9u;
};

verified unsigned advanced(const Span& span)
    expects (span.low <= span.high)
    ensures (result == span.high)
{
    ghost Span entry = span;
    Span current = span;
    while (current.low < current.high)
        invariant (current.low <= entry.high && current.high == entry.high && entry.high == span.high)
    {
        current.low = current.low + 1u;
    }
    return current.low;
}

verified unsigned counted(const Reading& reading, unsigned n)
    ensures (result == n)
{
    ghost Reading entry = reading;
    ghost Phase phase = reading.phase;
    ghost unsigned marks[2] = {n, 0u};
    unsigned i = 0u;
    while (i < n)
        invariant (i <= marks[0] && marks[0] == n && phase == entry.phase)
    {
        ++i;
    }
    return i;
}

// A class gives its members the values its default member initializers state;
// a scalar holds none, and nothing here reads it.
verified unsigned limited(unsigned n)
    expects (n <= 9u)
    ensures (result == n)
{
    ghost Limits limits;
    ghost unsigned unread;
    ghost Span pair{n, limits.ceiling};
    unsigned i = 0u;
    while (i < n)
        invariant (i <= pair.low && pair.low == n && n <= pair.high)
    {
        ++i;
    }
    return i;
}

verified unsigned through(const unsigned* p, unsigned n)
    expects (readable(p))
    ensures (result == n)
{
    ghost unsigned seen = *p;
    ghost unsigned twice = seen;
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n && twice == seen)
    {
        ++i;
    }
    return i;
}

verified std::size_t length(const std::vector<unsigned>& values)
    ensures (result == values.size())
{
    ghost std::size_t entry = values.size();
    std::size_t i = 0u;
    while (i < values.size())
        invariant (i <= entry && entry == values.size())
    {
        ++i;
    }
    return i;
}

verified unsigned present(const std::optional<unsigned>& held, unsigned n)
    ensures (result == n)
{
    ghost std::optional<unsigned> entry = held;
    ghost bool holds = entry.has_value();
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n && holds == held.has_value())
    {
        ++i;
    }
    return i;
}

int main() {
    // Instantiate the specialization in the executing program as well.
    const std::optional<unsigned> held{3u};
    return present(held, 2u) == 2u && present(std::nullopt, 3u) == 3u ? 0 : 1;
}
