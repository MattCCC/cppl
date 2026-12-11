// Locals declared without an initializer (SPEC.md DEFINEDBEHAVIOR-010). Each
// read stands on a path that has assigned the local, so none reads an
// indeterminate value, and what the read sees is the value that path wrote.
// The refused counterparts are `negative/uninit_*.cpp`, driven by
// `negative/uninitialized_locals.sh`.
#include <cstdint>
#include <cstdio>

// Every branch assigns before the join.
verified std::uint32_t both_branches(std::uint32_t y)
    ensures (result == (y > 10u ? 1u : 2u))
{
    std::uint32_t x;
    if (y > 10u) {
        x = 1u;
    } else {
        x = 2u;
    }
    return x;
}

// An assignment, then an update that reads what it assigned.
verified std::uint32_t assigned_then_updated(std::uint32_t y)
    expects (y < 100u)
    ensures (result == y + 1u)
{
    std::uint32_t x;
    x = y;
    x += 1u;
    return x;
}

verified bool flag_of(std::uint32_t y)
    ensures (result == (y > 3u))
{
    bool big;
    big = y > 3u;
    return big;
}

// The path that does not assign leaves before the read.
verified std::uint32_t assigned_where_read(std::uint32_t y)
    ensures (result == y)
{
    std::uint32_t x;
    if (y > 0u) {
        x = y;
    } else {
        return 0u;
    }
    return x;
}

// Read inside each iteration after the iteration assigns it.
verified std::uint32_t assigned_in_each_iteration(std::uint32_t n)
    expects (n <= 10u)
    ensures (result == n)
{
    std::uint32_t total = 0u;
    std::uint32_t step;
    for (std::uint32_t i = 0u; i < n; ++i)
        invariant (i <= n && total == i)
        decreases (n - i)
    {
        step = 1u;
        total = total + step;
    }
    return total;
}

int main() {
    std::printf("%u %u %d %u %u\n", static_cast<unsigned>(both_branches(3u)),
                static_cast<unsigned>(assigned_then_updated(4u)), flag_of(5u) ? 1 : 0,
                static_cast<unsigned>(assigned_where_read(7u)), static_cast<unsigned>(assigned_in_each_iteration(6u)));
    return 0;
}
