// Locals declared without an initializer (SPEC.md DEFINEDBEHAVIOR-010,
// STORAGE-004). Every read owes that the local was assigned on the runtime
// paths that evaluate it, and the kernel proves it: where the path assigned
// it, through short-circuiting and correlated conditions, and across loops by
// invariants that read the local only where it was assigned. What a read sees
// is the value its path wrote. The refused counterparts are
// `negative/uninit_*.cpp`, driven by `negative/uninitialized_locals.sh`.
#include <cstdio>

type Small = unsigned where (self < 10u);

// Every branch assigns before the join.
verified unsigned both_branches(unsigned y)
    ensures (result == (y > 10u ? 1u : 2u))
{
    unsigned x;
    if (y > 10u) {
        x = 1u;
    } else {
        x = 2u;
    }
    return x;
}

// An assignment, then an update that reads what it assigned.
verified unsigned assigned_then_updated(unsigned y)
    expects (y < 100u)
    ensures (result == y + 1u)
{
    unsigned x;
    x = y;
    x += 1u;
    return x;
}

verified bool flag_of(unsigned y)
    ensures (result == (y > 3u))
{
    bool big;
    big = y > 3u;
    return big;
}

// The path that does not assign leaves before the read.
verified unsigned assigned_where_read(unsigned y)
    ensures (result == y)
{
    unsigned x;
    if (y > 0u) {
        x = y;
    } else {
        return 0u;
    }
    return x;
}

// `&&` evaluates the read only where the path assigned the local.
verified unsigned short_circuit(unsigned y)
    ensures (result == (y > 0u ? 1u : 0u))
{
    unsigned x;
    if (y > 0u) {
        x = 1u;
    }
    return (y > 0u && x == 1u) ? 1u : 0u;
}

// The path that skips the assignment and reaches the read does not exist.
verified unsigned correlated(unsigned y)
    ensures (result == y)
{
    unsigned x;
    if (y > 0u) {
        x = y;
    }
    if (y > 0u) {
        return x;
    }
    return 0u;
}

// Read inside each iteration after the iteration assigns it.
verified unsigned assigned_in_each_iteration(unsigned n)
    expects (n <= 10u)
    ensures (result == n)
{
    unsigned total = 0u;
    unsigned step;
    for (unsigned i = 0u; i < n; ++i)
        invariant (i <= n && total == i)
        decreases (n - i)
    {
        step = 1u;
        total = total + step;
    }
    return total;
}

// A loop that runs at least once assigns the local; the invariant states it
// by reading the local only once an iteration has.
verified unsigned last_index(unsigned n)
    expects (n >= 1u && n <= 10u)
    ensures (result == n - 1u)
{
    unsigned last;
    for (unsigned i = 0u; i < n; ++i)
        invariant (i <= n && (i > 0u ==> last == i - 1u))
        decreases (n - i)
    {
        last = i;
    }
    return last;
}

// A search: the position is assigned exactly when it is found.
verified unsigned search(unsigned n, unsigned key)
    expects (n <= 100u)
    ensures (result <= n)
{
    bool found = false;
    unsigned where;
    for (unsigned i = 0u; i < n; ++i)
        invariant (i <= n && (found ==> where < n))
        decreases (n - i)
    {
        if (i == key) {
            found = true;
            where = i;
        }
    }
    if (found) {
        return where;
    }
    return n;
}

// Binding a reference reads nothing; a write through it assigns the local.
verified unsigned through_reference(unsigned y)
    ensures (result == y)
{
    unsigned x;
    unsigned& r = x;
    r = y;
    return x;
}

// A refined local owes its predicate at each write and at none before.
verified unsigned refined(unsigned y)
    ensures (result < 10u)
{
    Small s;
    if (y < 10u) {
        s = y;
    } else {
        s = 9u;
    }
    return s;
}

int main() {
    std::printf("%u %u %d %u %u %u %u %u %u %u %u\n", both_branches(3u), assigned_then_updated(4u), flag_of(5u) ? 1 : 0,
                assigned_where_read(7u), short_circuit(2u), correlated(8u), assigned_in_each_iteration(6u),
                last_index(4u), search(9u, 5u), through_reference(11u), refined(20u));
    return 0;
}
