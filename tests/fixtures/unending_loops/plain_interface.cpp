// SPEC: CORRECT-007, MODULE-001
// A loop that need not end, in a function that a module exports and that is
// neither inline nor a template: its own unit alone compiles it, so the module
// interface is written, and a unit that imports the module calls it there
// (tests/e2e/unending_loops.sh).
export module plain_interface;

export verified unsigned reach(unsigned n)
    ensures (result == 1u && n % 2u == 0u)
{
    unsigned i = 0u;
    while (i != n)
        invariant (i % 2u == 0u)
    {
        i = i + 2u;
    }
    return 1u;
}
