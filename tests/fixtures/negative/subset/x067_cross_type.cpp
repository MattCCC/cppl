// SPEC: CONSTRUCT-067, EXPR-024
verified int probe(unsigned x)
    ensures (result == 0)
{
    return reinterpret_cast<const int&>(x);
}
