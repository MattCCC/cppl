// SPEC: CONTRACT-014, CLASS-006, CLASS-017, CORPUS-030
// A caller through the base supposes its postcondition, so an override that
// guarantees less is refused -- here one level down, against an abstract
// override that is itself checked against the interface it overrides.
namespace {

struct Shape {
    virtual ~Shape() = default;

    virtual verified unsigned sides() const
        ensures (result >= 3u) = 0;
};

struct Polygon : Shape {
    verified unsigned sides() const override
        ensures (result >= 4u) = 0;
};

struct Square final : Polygon {
    verified unsigned sides() const override
        ensures (result >= 3u)
    {
        return 3u;
    }
};

verified unsigned corners(const Polygon& polygon)
    ensures (result >= 4u)
{
    return polygon.sides();
}

} // namespace

int main() {
    const Square square;
    return corners(square) == 3u ? 0 : 1;
}
