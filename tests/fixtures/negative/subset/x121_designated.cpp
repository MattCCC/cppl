// SPEC: CONSTRUCT-121, MEM-007
union Word {
    unsigned whole;
    unsigned other;
};

verified unsigned probe(unsigned x)
    ensures (result == x)
{
    return Word{.other = x}.whole;
}
