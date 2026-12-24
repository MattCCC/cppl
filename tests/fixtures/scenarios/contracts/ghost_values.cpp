// A ghost is there for the proof alone: it records a value, the program never
// reads it, and a wrong claim about it is as wrong as any other.
//
// SPEC: GHOST-001, GHOST-002, ERASE-001

namespace ghost_values {

verified unsigned true_records_the_value_before(unsigned n)
    expects (n < 100u)
    ensures (result == old(n) + 1u)
{
    ghost unsigned before = n;
    n += 1u;
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n && n == before + 1u)
    {
        ++i;
    }
    return i;
}

verified unsigned true_bound_of_a_loop(unsigned n)
    expects (n <= 1000u)
    ensures (result == n)
{
    ghost unsigned bound = n;
    unsigned i = 0u;
    while (i < n)
        invariant (i <= bound && bound == n)
    {
        ++i;
    }
    return i;
}

verified unsigned false_bound_of_a_loop(unsigned n)
    expects (n <= 1000u)
    ensures (result == n)
{
    ghost unsigned bound = 10u;
    unsigned i = 0u;
    while (i < n)
        invariant (i <= bound && i <= n)
    {
        ++i;
    }
    return i;
}

// The program may not depend on what is erased.
verified unsigned false_result_reads_a_ghost(unsigned n)
    ensures (result == n)
{
    ghost unsigned kept = n;
    return kept;
}

verified unsigned false_branch_reads_a_ghost(unsigned n)
    ensures (result == 1u)
{
    ghost unsigned kept = n;
    if (kept == n) {
        return 1u;
    }
    return 0u;
}

verified unsigned false_ghost_changes_the_program(unsigned n)
    expects (n < 100u)
    ensures (result == n + 1u)
{
    ghost unsigned stepped = ++n;
    return n;
}

} // namespace ghost_values
