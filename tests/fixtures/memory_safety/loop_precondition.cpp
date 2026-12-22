// Twins of loop_counted.cpp whose loops state a measure the kernel proves to
// descend, but under a precondition: an `expects` clause, or a refined
// parameter whose refinement a caller must establish. The certificate rests
// on no entry contract, and termination proven under one does not hold for a
// caller that does not establish it, so each is refused (SPEC.md MEM-060).
type Small = unsigned where (self < 100u);

verified unsigned bounded(unsigned n)
    expects (n < 100u)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        i = i + 1u;
    }
    return i;
}

verified unsigned refined(Small n)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        i = i + 1u;
    }
    return i;
}
