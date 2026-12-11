// SPEC: CONSTRUCT-059
// RFC 0022, the V1 verified subset: a verified body may use this construct, virtual call,
// and it is modeled. Its refused twin is negative/subset/x059_virtual_call.cpp.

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
        ensures (result == 4u)
    {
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
    const Shape shape;
    const Square square;
    return probe(shape) == 3u && probe(square) == 4u ? 0 : 1;
}
