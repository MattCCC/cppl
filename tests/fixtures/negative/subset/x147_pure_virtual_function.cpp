// SPEC: CONSTRUCT-147
// RFC 0022: the refused twin of subset/x147_pure_virtual_function.cpp (pure virtual function), the same program
// with one thing changed, so the construct is shown modeled rather than passed over.

namespace {

struct Shape {
    virtual ~Shape() = default;

    virtual verified unsigned sides() const
        ensures (result >= 3u) = 0;
};

struct Triangle final : Shape {
    verified unsigned sides() const override
        ensures (result == 3u)
    {
        return 3u;
    }
};

struct Square final : Shape {
    unsigned sides() const override {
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
    const Triangle triangle;
    const Square square;
    return probe(triangle) == 3u && probe(square) == 4u ? 0 : 1;
}
