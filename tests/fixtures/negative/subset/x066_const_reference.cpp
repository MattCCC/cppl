// SPEC: CONSTRUCT-066
verified unsigned probe(unsigned x)
    ensures (result == 0u)
{
    unsigned copy = 0u;
    copy = x;
    return const_cast<const unsigned&>(copy);
}

int main() {
    return probe(2u) == 2u ? 0 : 1;
}
