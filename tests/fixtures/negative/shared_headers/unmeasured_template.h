/* Refused by --cppl-emit-erased-header: a template is compiled in every unit
 * that instantiates it, as in unmeasured_inline.h. */
#ifdef __cplusplus
template <typename T>
verified unsigned halted(T n)
    ensures (result == 1u && n % 2u == 0u)
{
    T i = 0u;
    while (i != n)
        invariant (i % 2u == 0u)
    {
        i = i + 2u;
    }
    return 1u;
}
#endif
