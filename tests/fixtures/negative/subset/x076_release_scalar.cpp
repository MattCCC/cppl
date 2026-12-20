// SPEC: CONSTRUCT-076, EXPR-026, EXPR-027, DEFINEDBEHAVIOR-015
verified unsigned probe(unsigned x)
    ensures (result == 0u)
{
    unsigned* cell = new unsigned(0u);
    *cell = x;
    unsigned value = *cell;
    delete cell;
    return value;
}

int main() {
    return probe(2u) == 2u ? 0 : 1;
}
