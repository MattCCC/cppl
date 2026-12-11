// SPEC: VERIFIED-022
// A designator Clang accepts that C++ does not have is refused by name: members
// named out of their declaration order or twice, a member of a member, a mix of
// named and positional elements, and an element of an array. The accepted
// counterpart is `designated` in fixtures/braced_values.cpp.

struct Pair {
    unsigned a;
    unsigned b;
};

struct Quad {
    Pair p;
    unsigned c;
};

verified Pair reordered(unsigned x)
    expects (x < 100u)
    ensures (result.b == x)
{
    return {.b = x, .a = 0u};
}

verified Pair twice(unsigned x)
    expects (x < 100u)
    ensures (result.a == x)
{
    return {.a = 0u, .a = x};
}

verified Quad nested(unsigned x)
    expects (x < 100u)
    ensures (result.p.a == x)
{
    return {.p.a = x, .c = 0u};
}

verified Pair mixed(unsigned x)
    expects (x < 100u)
    ensures (result.a == x)
{
    return {.a = x, 0u};
}

verified unsigned indexed(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    unsigned a[2] = {[1] = x};
    return a[1];
}

int main() {
    return 0;
}
