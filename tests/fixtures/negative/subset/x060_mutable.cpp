// SPEC: CONSTRUCT-060, CLASS-007
verified static unsigned identity(unsigned x)
    ensures (result == x)
{
    return x;
}

verified unsigned probe(unsigned x)
    ensures (result == x)
{
    auto operation = identity;
    return operation(x);
}
