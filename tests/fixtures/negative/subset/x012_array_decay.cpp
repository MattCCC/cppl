// SPEC: CONSTRUCT-012
verified unsigned probe(unsigned x)
    ensures (result == 0u)
{
    unsigned values[2] = {0u, x};
    return values[1];
}

int main() {
    return probe(2u) == 2u ? 0 : 1;
}
