// SPEC: CONSTRUCT-108
constexpr unsigned offset = 4u;

verified unsigned probe(unsigned x)
    expects (x < 50u)
    ensures (result == x + 3u)
{
    return x + offset;
}

int main() {
    return probe(2u) == 6u ? 0 : 1;
}
