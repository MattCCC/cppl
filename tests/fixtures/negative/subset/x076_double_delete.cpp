verified unsigned probe(unsigned x)
    ensures (result == x)
{
    unsigned* cell = new unsigned(0u);
    *cell = x;
    unsigned value = *cell;
    delete cell;
    delete cell;
    return value;
}

int main() {
    return probe(2u) == 2u ? 0 : 1;
}
