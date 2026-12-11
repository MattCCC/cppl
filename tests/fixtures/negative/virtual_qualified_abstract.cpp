// SPEC: CLASS-016, CLASS-017, EDGECASE-037
// A call naming a pure virtual function by qualification runs that function,
// and one with no definition has no body to run: its contract describes its
// overrides only.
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
        return 4u;
    }
};

verified unsigned probe(const Shape& shape)
    ensures (result >= 3u)
{
    return shape.Shape::sides();
}

} // namespace

int main() {
    const Square square;
    return probe(square) == 4u ? 0 : 1;
}
