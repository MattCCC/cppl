// SPEC: CLASS-016, CLASS-017
// A class declared in a function body may override as well as any other; it
// is found there, and refused for not being verified.
namespace {

struct Shape {
    virtual ~Shape() = default;

    virtual verified unsigned sides() const
        ensures (result >= 3u) = 0;
};

verified unsigned probe(const Shape& shape)
    ensures (result >= 3u)
{
    return shape.sides();
}

} // namespace

int main() {
    struct Line : Shape {
        unsigned sides() const override {
            return 1u;
        }
    };
    const Line line;
    return probe(line) == 1u ? 0 : 1;
}
