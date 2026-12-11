// SPEC: CLASS-011, CLASS-016, VERIFIED-038
// A call through a pointer reads the object it designates, so the pointer must
// be readable even where the function called reads no member.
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

verified unsigned probe(const Shape* shape)
    ensures (result >= 3u)
{
    return shape->sides();
}

} // namespace

int main() {
    const Square square;
    return probe(&square) == 4u ? 0 : 1;
}
