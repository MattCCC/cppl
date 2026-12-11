// SPEC: VERIFIED-022
// A list naming its members initializes the ones it names and value-initializes
// the rest, in declaration order, so a claim that a member it leaves out holds
// the value given to the next one is false, and so is one that an element read
// a later element's effect. The accepted counterparts are `designated_gap` and
// `designated_returned` in fixtures/braced_values.cpp.

struct Pair {
    unsigned a;
    unsigned b;
};

struct Quad {
    Pair p;
    unsigned c;
};

verified unsigned gap_filled(unsigned x)
    expects (x < 100u)
    ensures (result == x + x)
{
    Quad q{.c = x};
    return q.p.b + q.c;
}

verified Pair named_late(unsigned x)
    expects (x < 100u)
    ensures (result.a == result.b)
{
    return {.a = x++, .b = x};
}

int main() {
    return 0;
}
