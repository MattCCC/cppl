/* Refused by --cppl-emit-erased-header: every unit that includes the erased
 * header compiles the function itself, and its compiler lets it return where
 * the loop does not end, for an odd number. */
static inline verified unsigned halted(unsigned n)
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
