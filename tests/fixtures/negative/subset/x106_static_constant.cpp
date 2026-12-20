// SPEC: CONSTRUCT-106
verified unsigned probe(unsigned x)
    expects (x < 50u)
    ensures (result == x * 2u)
{
    static constexpr unsigned factor = 3u;
    return x * factor;
}

int main() {
    return probe(2u) == 6u ? 0 : 1;
}
