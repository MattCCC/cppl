// SPEC: CLASS-016
// TRUST.md TCB-DISPATCH-002
// A class template deriving from a base its arguments decide may override in
// a specialization no declaration of the unit shows, so a call that might run
// one is refused, whether or not anything instantiates it.
namespace {

struct Shape {
    virtual ~Shape() = default;

    virtual verified unsigned sides() const
        ensures (result >= 3u) = 0;
};

template <typename Base> struct Wrapped : Base {
    unsigned sides() const override {
        return 1u;
    }
};

verified unsigned probe(const Shape& shape)
    ensures (result >= 3u)
{
    return shape.sides();
}

} // namespace

int main() {
    const Wrapped<Shape> wrapped;
    return probe(wrapped) == 1u ? 0 : 1;
}
