/* Each loop of a verified function that is defined here is shown to end, so a
 * compiler that takes it to end, as C and C++ let one, builds what the contract
 * is proven of: this header is erased (tests/negative/erased_headers.sh). */

static inline verified unsigned drained(unsigned n)
    ensures (result == 0u)
{
    while (n != 0u)
        decreases (n)
    {
        n = n - 1u;
    }
    return n;
}

/* Defined in a source file, and compiled there as its loops need. */
verified unsigned drained_apart(unsigned n)
    ensures (result == 0u);

/* No contract is stated of this one, whose loop need not end. */
static inline unsigned spun(unsigned n) {
    while (n != 0u) {
        n = n - 2u;
    }
    return n;
}

#ifdef __cplusplus
template <typename T>
verified T drained_as(T n)
    ensures (result == 0u)
{
    do
        decreases (n)
    {
        n = n / 2u;
    } while (n != 0u);
    return n;
}
#endif
