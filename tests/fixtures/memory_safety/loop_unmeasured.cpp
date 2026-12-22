// The twin of loop_counted.cpp: the same loop states no measure, so its
// verification proves only partial correctness, nothing proves that the loop
// ends, and the profile refuses the function by name (SPEC.md MEM-060).
verified unsigned counted(unsigned n)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
    {
        i = i + 1u;
    }
    return i;
}
