// SPEC: CONSTRUCT-121
union Word {
    unsigned whole;
    int other;
};

verified unsigned probe(unsigned x)
    ensures (result == 1u)
{
    return Word{x}.whole;
}

int main() {
    return probe(2u) == 2u ? 0 : 1;
}
