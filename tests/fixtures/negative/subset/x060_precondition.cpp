// SPEC: CLASS-007, CONSTRUCT-060
verified static unsigned step(unsigned value)
    expects (value < 100u)
    ensures (result == value + 1u)
{
    return value + 1u;
}

verified unsigned probe(unsigned x)
    ensures (result == x + 1u)
{
    const auto operation = step;
    return operation(x);
}
