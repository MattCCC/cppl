// SPEC: CONSTRUCT-138, MODULE-002, TUBOUND-004
import exported;

extern "C++" {
verified unsigned step(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u);
}

verified unsigned probe(unsigned x)
    expects (x < 50u)
    ensures (result == x + 1u)
{
    return step(x);
}

int main() {
    return probe(2u) == 3u ? 0 : 1;
}
