// SPEC: CONSTRUCT-104, PURE-002
verified pure unsigned probe(unsigned x)
    ensures (result == x)
{
    asm volatile("" : : "r"(x));
    return x;
}
