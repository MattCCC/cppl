// SPEC: CONSTRUCT-067
verified unsigned probe(unsigned x)
    ensures (result == 1u)
{
    return reinterpret_cast<const unsigned&>(x);
}

int main() {
    return probe(2u) == 2u ? 0 : 1;
}
