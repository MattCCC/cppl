// Two functions with the same loop, the twin of loop_counted.cpp: `counted` is
// verified and its loop's termination proven, so it stays covered; `copied` is
// ordinary C++, no verification proves that its loop ends, and it alone is
// refused (SPEC.md MEM-060).
verified unsigned counted(unsigned n)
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

unsigned copied(unsigned n) {
    unsigned i = 0u;
    while (i < n) {
        i = i + 1u;
    }
    return i;
}
