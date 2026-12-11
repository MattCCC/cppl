// SPEC: CONSTRUCT-059
// RFC 0022: the refused twin of subset/x059_virtual_call.cpp (virtual call), the same program
// with one thing changed, so the construct is shown modeled rather than passed over.

namespace {

struct Shape {
    virtual ~Shape() = default;

    virtual verified unsigned sides() const
        ensures (result >= 3u)
    {
        return 3u;
    }
};

struct Square final : Shape {
    verified unsigned sides() const override
        ensures (result == 2u)
    {
        return 2u;
    }
};

verified unsigned probe(const Shape& shape)
    ensures (result >= 3u)
{
    return shape.sides();
}

} // namespace

int main() {
    const Shape shape;
    const Square square;
    return probe(shape) == 3u && probe(square) == 2u ? 0 : 1;
}
