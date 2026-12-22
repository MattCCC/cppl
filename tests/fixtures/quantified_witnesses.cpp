// SPEC: EXISTS-001, EXISTS-002, EXISTS-003, EXISTS-004, DEP-007,
// CXXTYPE-015, INDUCT-001, INDUCT-005, ARITH-007, ARITH-008.
type Below(unsigned n) = unsigned where (self < n);

law linked(unsigned n)
    proves (exists (unsigned x, unsigned y) { x + 37u == y && y == n });

law predecessor(unsigned n)
    expects (n > 0u)
    proves (exists (Below<n> x) { forall (unsigned i) { x + 1u == n && i <= i } });

law from_length(@Seq<unsigned> s)
    proves (exists (@Z x) { forall (@N i) { x + 37 == @Z(size(s)) } });

law signed_dividend()
    proves (exists (@Z z) { z / 11 == -17 && z % 11 == -4 });

law promoted()
    proves (exists (unsigned char x) { static_cast<unsigned>(x) + 52u == 255u });

law doubled()
    proves (exists (unsigned x) { x + x == 102u && x < 100u });

law prefix_witness(@Set<@N> s, @N bound)
    expects (contains(s, @N(0)) && forall (@N m) { m < bound ==> contains(s, m) ==> contains(s, m + 1) })
    proves (exists (@N k) { k == bound && forall (@N n) { n <= k ==> contains(s, n) } });

// SPEC: CONTRACT-016, TERMINATION-008, DEP-006, ERASE-003.
// The recursive call and its verified caller both owe the quantified
// entry condition. The result remains a member at the original index.
verified auto down(const unsigned n, const Below<n> i) -> Below<n>
    invariant (exists (unsigned x, unsigned y) { x + 37u == y && y == n })
    ensures (result == 0u)
    decreases (@N(i))
{
    if (i == 0u)
        return i;
    return down(n, i - 1u);
}

verified unsigned start()
    ensures (result == 0u)
{
    return down(8u, 7u);
}

// SPEC: LOOP-002, LOOP-005, LOOP-009, TERMINATION-008, SPEC.md 11.4.
// The inner result must retain its dependent bound at the outer call.
verified void drain(const unsigned n, unsigned& i)
    expects (i < n)
    ensures (i == 0u && i <= old(i))
    decreases (@N(i))
{
    while (i > 0u)
        invariant (i < n && exists (unsigned x, unsigned y) { x + 37u == y && y == i })
        decreases (@N(i))
    {
        i = down(n, down(n, i - 1u));
    }
}

int main() {
    unsigned value = 5u;
    drain(6u, value);
    return start() == 0u && value == 0u ? 0 : 1;
}
