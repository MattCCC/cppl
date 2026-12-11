// SPEC: CLASS-016, TUBOUND-001
// A class of external linkage that is not final, with a function that is not
// final, may be derived from in a unit this one never sees, whose override no
// check here covers: a call dispatched through it is refused. The same call
// through a final class or a final function is verified
// (fixtures/virtual_functions.cpp).
struct Shape {
    virtual ~Shape() = default;

    virtual verified unsigned sides() const
        ensures (result >= 3u)
    {
        return 3u;
    }
};

verified unsigned probe(const Shape& shape)
    ensures (result >= 3u)
{
    return shape.sides();
}

int main() {
    const Shape shape;
    return probe(shape) == 3u ? 0 : 1;
}
