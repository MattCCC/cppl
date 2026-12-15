// SPEC: DEP-006, DEP-007
// What a membership in an earlier parameter's family does not imply, and what
// a caller owes of one. The accepted counterpart is
// `fixtures/dependent_signatures.cpp`.
type Index(unsigned n) = unsigned where (self < n);
type Window(unsigned lo, unsigned hi) = unsigned where (lo <= self && self < hi);

law beyond(unsigned n, Index<n> i, unsigned m)
    proves (i < m);

verified unsigned past(const unsigned n, const Index<n> i)
    ensures (result < n)
{
    return i + 1u;
}

verified auto reaches(const unsigned n, const unsigned i) -> Index<n>
    expects (i <= n)
{
    return i;
}

constexpr unsigned hidden = 2u;

verified unsigned hides(const unsigned hidden, const Index<hidden> i)
    ensures (result < 2u)
{
    return i;
}

verified unsigned upper(const unsigned n, const Index<n> i, const unsigned m, const Window<i, m> j)
    ensures (result < m)
{
    return j;
}

verified unsigned outside_the_first()
    ensures (true)
{
    return upper(4u, 4u, 9u, 5u);
}

verified unsigned outside_the_second()
    ensures (true)
{
    return upper(4u, 3u, 9u, 2u);
}
