// SPEC: CONSTRUCT-137, MODULE-001, MODULE-002
export module annex;
export unsigned probe(unsigned);

verified unsigned probe(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    return x + 1u;
}
