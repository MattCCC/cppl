// SPEC: UNSAFE-005, EXPR-002
// FLAGS: -finstrument-functions
// REFUSED: with '-finstrument-functions' its functions call one that the program may define
// With this option every function calls a hook another unit may define, so a
// call between two reads may change what the second one reads.

verified unsigned same(unsigned x)
    ensures (result == x)
{
    return x;
}

verified unsigned false_hook_runs_between_two_reads(const unsigned& x)
    ensures (result == 0u)
{
    const unsigned before = x;
    const unsigned other = same(1u);
    return (x - before) + (other - 1u);
}
