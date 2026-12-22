// The twin of loop_counted.cpp whose verification rests on an assumption: a
// path after the loop is excluded by a proof of a trusted law, which is false.
// The contract is proven only relative to it, so it is not proven outright,
// and the profile refuses the function by name (SPEC.md MEM-060).
trusted law broken()
    proves (1u == 2u);

proof impossible()
    proves (1u == 2u)
{
    exact broken;
}

verified unsigned assumed(unsigned n)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        i = i + 1u;
    }
    if (i > n) {
        contradiction impossible;
    }
    return i;
}
