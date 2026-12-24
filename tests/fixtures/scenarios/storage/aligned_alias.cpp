// SPEC: DECLCOVER-021, DEFINEDBEHAVIOR-011
// An alias may state a stricter alignment than its type has, and the compiler
// assumes it of whatever the alias designates.
// REFUSED: an alias aligned to 16 bytes where 'unsigned int' is aligned to 4

typedef unsigned Aligned __attribute__((aligned(16)));

verified void clear_aligned(Aligned* place)
    expects (writable(place))
    ensures (*place == 0u)
{
    *place = 0u;
}

verified unsigned false_less_aligned_argument()
    ensures (result == 0u)
{
    unsigned plain[3] = {1u, 1u, 1u};
    clear_aligned(&plain[1]);
    return plain[1];
}
