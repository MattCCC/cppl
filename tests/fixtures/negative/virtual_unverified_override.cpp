// SPEC: CLASS-016, CLASS-017
// A call through a verified virtual function may run any override, so every
// override must be verified and checked against it: one written without
// 'verified' is refused where it is declared, and so is one that overrides
// without saying so, since Clang resolves what it overrides.
namespace {

struct Shape {
    virtual ~Shape() = default;

    virtual verified unsigned sides() const
        ensures (result >= 3u) = 0;
};

struct Square final : Shape {
    unsigned sides() const override {
        return 4u;
    }
};

struct Pentagon final : Shape {
    unsigned sides() const {
        return 5u;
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
    const Pentagon pentagon;
    return probe(square) == 4u && probe(pentagon) == 5u ? 0 : 1;
}
