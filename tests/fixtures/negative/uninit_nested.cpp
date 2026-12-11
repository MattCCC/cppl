// A nested member is tracked on its own: assigning its sibling does not assign
// it.

struct Pair {
    unsigned a;
    unsigned b;
};

struct Outer {
    Pair inner;
    unsigned c;
};

verified unsigned inner(unsigned y)
    ensures (result == y)
{
    Outer o;
    o.inner.a = y;
    o.c = y;
    return o.inner.b;
}

int main() {
    return static_cast<int>(inner(1u));
}
