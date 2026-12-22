// The refused twin of fixtures/scoped_formal_invariants.cpp
// (tests/negative/refused_twins.sh): the same program, except that the
// invariant of `count` claims `k < n` of `i` itself, which is `n` where `n` is
// zero and after the last iteration.
type SmallLoop = unsigned where (self < 10u);

verified unsigned count(unsigned n)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n && (forall (unsigned k) { k <= i ==> k < n }) &&
                   (forall (SmallLoop k) { Eq<unsigned>(k, k) }) &&
                   (exists (unsigned k) { Eq<unsigned>(k, i) }))
        decreases (n - i)
    {
        ++i;
    }
    return i;
}

verified unsigned nested(unsigned n)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n &&
                   (forall (unsigned a) { forall (unsigned b) { a == b ==> Eq<unsigned>(a + i, b + i) } }))
        decreases (n - i)
    {
        ++i;
    }
    return i;
}

int main() {
    return count(4u) == 4u && nested(7u) == 7u ? 0 : 1;
}
