// SPEC: CONSTRUCT-112
// Refused: a class with a base keeps members the decomposition reaches
// through the base, which this implementation does not decompose.
// The accepted counterpart is fixtures/structured_bindings.cpp.

struct Base {
    unsigned a;
};

struct Derived : Base {};

verified unsigned inherited(Derived d)
    ensures (result == d.a)
{
    auto [a] = d;
    return a;
}

int main() {
    return 0;
}
