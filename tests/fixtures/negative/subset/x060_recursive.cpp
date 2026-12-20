// SPEC: CONSTRUCT-060, CLASS-007
verified static unsigned probe(unsigned x)
    ensures (result == x)
{
    const auto operation = &probe;
    return operation(x);
}
