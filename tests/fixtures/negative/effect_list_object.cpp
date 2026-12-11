// SPEC: EXPR-002
// Refused: an element of a braced list that is an object, not a value, before
// a later element's side effect: it would have to be read where it stands, and
// only an integer, `bool` or enumeration element is.
// The accepted counterpart is fixtures/nested_effects.cpp.

struct Pair {
    unsigned a;
    unsigned b;
};

struct Holder {
    Pair p;
    unsigned c;
};

verified unsigned held(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    Pair q{x, x};
    Holder h{q, x++};
    return h.p.a + 1u;
}

int main() {
    return 0;
}
