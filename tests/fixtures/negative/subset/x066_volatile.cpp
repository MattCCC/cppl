// SPEC: CONSTRUCT-066, EXPR-024
verified unsigned probe(const volatile unsigned& x)
    ensures (result == 0u)
{
    return const_cast<const unsigned&>(x);
}
