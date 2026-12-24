/* Refused by --cppl-emit-erased-header: the contract stands on the declaration
 * and the loop in a definition that states none, as in unmeasured_inline.h. */
static inline verified unsigned halted(unsigned n)
    ensures (result == 1u);

static inline unsigned halted(unsigned n) {
    for (; n != 0u; n = n - 2u) {
    }
    return 1u;
}
