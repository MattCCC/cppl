// SPEC: CONSTRUCT-060
verified static unsigned step(unsigned value)
    expects (value < 100u)
    ensures (result == value + 60u)
{
    return value + 60u;
}

verified unsigned probe(unsigned x)
    expects (x < 50u)
    ensures (result == x + 60u)
{
    const auto operation = &step;
    return operation(x);
}

int main() {
    return probe(2u) == 62u ? 0 : 1;
}
