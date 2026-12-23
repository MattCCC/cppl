// A small unit whose second body owes the kernel one proposition: the quotient
// is defined because the branch excludes a zero divisor (MEM-063). Its resource
// check is recorded as shared.records, which the reference resource checker
// accepts and of which tests/fixtures/negative/resource_reference holds the
// records with one change each (tests/formal/resource-reference.sh).
verified unsigned kept(unsigned value)
    ensures (result == value)
{
    return value;
}

unsigned shared(unsigned x, unsigned d) {
    if (d > 0u) {
        return x / d;
    }
    return 0u;
}
