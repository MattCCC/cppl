// SPEC: CLASS-016, UNSAFE-003
// TRUST.md TCB-UNSAFE-004
// An override whose unsafe code may write the object it runs on may write
// storage of a derived class no caller through the base holds, so a call
// that may dispatch to it is refused.
namespace {

struct Shape {
    virtual ~Shape() = default;

    virtual verified unsigned sides() const
        ensures (result >= 3u) = 0;
};

struct Square final : Shape {
    verified unsigned sides() const override
        ensures (result == 4u)
    {
        unsafe {}
        return 4u;
    }
};

verified unsigned probe(const Shape& shape)
    ensures (result >= 3u)
{
    return shape.sides();
}

} // namespace

int main() {
    const Square square;
    return probe(square) == 4u ? 0 : 1;
}
