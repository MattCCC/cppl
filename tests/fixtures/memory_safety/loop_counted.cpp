// Loops whose termination the ordinary verification proves (SPEC.md MEM-060).
// Each loop may begin another iteration, so its modeled program has a cycle,
// and C++ leaves undefined an execution in which such a loop never ends
// ([intro.progress]). Each function is verified, states no precondition, and
// each of its loops states a measure whose descent the kernel proves outright,
// so the profile covers it and its report names the loops it relies on. Two
// loop statements on one line are told apart by their columns. The refused
// twins are loop_unmeasured.cpp, loop_precondition.cpp, loop_assumed.cpp,
// loop_nested.cpp, loop_one_proven.cpp, loop_overloads.cpp and
// loop_internal.cpp.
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

verified unsigned summed(unsigned n)
    ensures (result == n)
{
    unsigned total = 0u;
    for (unsigned i = 0u; i < n; i = i + 1u)
        invariant (i <= n && total == i)
        decreases (n - i)
    {
        total = total + 1u;
    }
    return total;
}

verified unsigned nested(unsigned n)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        unsigned j = 0u;
        while (j < i)
            invariant (j <= i)
            decreases (i - j)
        {
            j = j + 1u;
        }
        i = i + 1u;
    }
    return i;
}

verified unsigned twice(unsigned n)
    ensures (result == n)
{
    unsigned i = 0u; unsigned j = 0u;
    while (i < n) invariant (i <= n) decreases (n - i) { i = i + 1u; } while (j < n) invariant (j <= n) decreases (n - j) { j = j + 1u; }
    return j;
}
