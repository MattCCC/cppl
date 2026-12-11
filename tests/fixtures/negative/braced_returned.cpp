// SPEC: VERIFIED-022
// A returned braced list initializes the result's members in the order they
// are declared, so a claim that reads them swapped is false, and so is one
// that a nested list's member left out holds anything but zero. The accepted
// counterparts are `returned` and `returned_nested` in fixtures/braced_values.cpp.

struct Pair {
    unsigned a;
    unsigned b;
};

struct Quad {
    Pair p;
    unsigned c;
};

verified Pair returned_swapped(unsigned x)
    expects (x < 100u)
    ensures (result.a == x + 1u && result.b == x)
{
    return {x, x + 1u};
}

verified Quad returned_left_out(unsigned x)
    expects (x < 100u)
    ensures (result.p.b == 3u)
{
    return Quad{{x}, 3u};
}

int main() {
    return 0;
}
