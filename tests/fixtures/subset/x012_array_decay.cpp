// SPEC: CONSTRUCT-012
verified unsigned probe(unsigned x)
    ensures (result == x)
{
    unsigned values[2] = {0u, x};
    return values[1];
}

int main() {
    return probe(2u) == 2u ? 0 : 1;
}
