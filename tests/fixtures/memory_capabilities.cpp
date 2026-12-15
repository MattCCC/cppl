// Memory capabilities owed at verified calls (SPEC.md 12.10 VERIFIED-013,
// VERIFIED-037, VERIFIED-043).
//
// A callee's contract may state `readable`/`writable` of a pointer parameter.
// Every verified call owes it: the caller passes one of its own pointer
// parameters and its own contract states a capability of the same kind on it.
// Where either side states an element count, the callee's may not exceed the
// caller's, and that comparison is a value obligation the kernel decides. Each
// refused counterpart is written out in `negative/memory_capability_*.cpp`.
#include <cstddef>
#include <cstdio>

verified void touch(unsigned* p)
    expects (writable(p))
{
    *p = 7u;
}

verified void fill(unsigned* p, unsigned n)
    expects (writable(p, n))
{
    if (n > 1u) {
        p[1u] = 5u;
    }
}

// The caller holds exactly what the callee requires.
verified void holds(unsigned* q)
    expects (writable(q))
{
    touch(q);
}

// A sized capability passed on whole: `m <= m`.
verified void holds_sized(unsigned* q, unsigned m)
    expects (writable(q, m))
{
    fill(q, m);
}

// A narrower region, and one object of a sized region, each under the path
// fact that makes the count fit: `m - 1u <= m` and `1u <= m` when `m > 3u`.
verified void narrower(unsigned* q, unsigned m)
    expects (writable(q, m))
{
    if (m > 3u) {
        fill(q, m - 1u);
        touch(q);
    }
}

// SPEC: VERIFIED-038
// A place formed by a read is written and read again under the capabilities
// stated for `p` itself, which a member function names past its implicit
// object. Twins of `memory_capability_write_after_read` and
// `memory_capability_read_after_write`.
struct Cell {
    unsigned seen;

    verified unsigned swap_in(unsigned* p)
        expects (readable(p) && writable(p))
        ensures (result == result)
    {
        unsigned first = *p;
        *p = 5u;
        return *p + first;
    }
};

// SPEC: VERIFIED-039, VERIFIED-040
// A local whose address was never taken is no pointee: a call that may write
// through a pointer keeps what is known of it. Twin of the
// `a_pointer_call_invalidates_*` cases in `negative/verified_storage.sh`.
verified unsigned keeps_local(unsigned* q)
    expects (writable(q))
    ensures (result == 3u)
{
    unsigned kept = 3u;
    touch(q);
    return kept;
}

// SPEC: VERIFIED-039
// Two constant indices through one pointer select distinct elements, so the
// second write keeps the first. Twin of
// `negative/memory_capability_constant_and_symbolic_index.cpp`.
verified unsigned constant_index_kept(unsigned* p, std::size_t n)
    expects (readable(p, n) && writable(p, n))
    ensures (result == 1u)
{
    if (2ul < n) {
        p[1] = 1u;
        p[2] = 5u;
        return p[1];
    }
    return 1u;
}

// SPEC: VERIFIED-038
// A region the contract shows to hold an object is reached without a
// subscript, read, written and called on. Twin of
// `negative/memory_capability_empty_access.cpp`.
struct Meter {
    unsigned level;

    verified void raise()
        ensures (level == 4u)
    {
        level = 4u;
    }
};

verified unsigned first_of(unsigned* p, unsigned n)
    expects (readable(p, n) && writable(p, n) && n > 0u)
    ensures (result == 9u)
{
    *p = 9u;
    return *p;
}

verified unsigned raised(Meter* m, unsigned n)
    expects (readable(m, n) && writable(m, n))
    ensures (result == (n > 0u ? 4u : 0u))
{
    if (n > 0u) {
        m->raise();
        return m->level;
    }
    return 0u;
}

// SPEC: VERIFIED-038
// A place one capability formed is reached again within the other's own
// extent. Twin of `negative/memory_capability_reused_extent.cpp`.
verified unsigned within_both(unsigned* p, unsigned i)
    expects (readable(p, 5u) && writable(p, 3u) && i < 3u)
    ensures (result == 6u)
{
    const unsigned held = p[i];
    p[i] = 6u;
    return p[i] + held - held;
}

int main() {
    unsigned cells[4] = {0u, 0u, 0u, 0u};
    Cell cell{0u};
    unsigned spare = 1u;
    if (cell.swap_in(&spare) != 6u) {
        return 1;
    }
    if (keeps_local(&spare) != 3u) {
        return 1;
    }
    unsigned row[3] = {0u, 0u, 0u};
    if (constant_index_kept(&row[0], 3ul) != 1u) {
        return 1;
    }
    unsigned five[5] = {1u, 2u, 3u, 4u, 5u};
    Meter meter{0u};
    if (first_of(&spare, 1u) != 9u || raised(&meter, 1u) != 4u || within_both(&five[0], 2u) != 6u) {
        return 1;
    }
    holds(&cells[0]);
    holds_sized(&cells[0], 4u);
    narrower(&cells[0], 4u);
    std::printf("%u %u\n", cells[0], cells[1]);
    return cells[0] == 7u && cells[1] == 5u ? 0 : 1;
}
