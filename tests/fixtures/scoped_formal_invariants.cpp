// SPEC: FORALL-001, EXISTS-001, LOOP-001, REFINE-003, ARITH-010.
// The invariant's quantifier must not alias the loop-carried counter, nor a
// binder that records the result of a characterized function application.
type SmallLoop = unsigned where (self < 10u);

verified unsigned count(unsigned n)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n && (forall (unsigned k) { k < i ==> k < n }) &&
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
