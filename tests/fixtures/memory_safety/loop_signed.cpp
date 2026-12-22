// The twin of loop_counted.cpp with a signed counter: the ordinary
// verification proves that the loop ends and that `++i` is defined, from the
// loop's condition. The modeled program requires the increment to be defined
// too (SPEC.md MEM-063). At the loop's head the counter's join version is
// named, and the entry and the back edge each assign its variable what they
// bring (MEM-061, MEM-062): the read in `++i` is the one the condition tested,
// so the kernel proves the increment defined, and the function is covered.
// Its refused twin is loop_relation.cpp.
verified int signed_counted(int n)
    ensures (result >= 0)
{
    int last = 0;
    for (int i = 0; i < n; ++i)
        invariant (0 <= i && 0 <= last)
        decreases (static_cast<unsigned>(n - i))
    {
        last = i;
    }
    return last;
}
