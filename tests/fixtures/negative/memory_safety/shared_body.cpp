// MEM-043. Each definition checks in isolation. Only a link can see
// whether the shared inline function has one meaning.
#if defined(SECOND_UNIT) && defined(DIFFERENT_BODY)
verified inline unsigned part(unsigned n)
    ensures (result == 6u)
{
    return 6u;
}
#else
verified inline unsigned part(unsigned n)
    ensures (result == n)
{
    return n;
}
#endif

#ifndef SECOND_UNIT
verified unsigned first(unsigned n)
    ensures (result == n)
{
    return part(n);
}
#endif
