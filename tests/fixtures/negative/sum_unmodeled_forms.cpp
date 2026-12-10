// SPEC: STDMODEL-003, STDMODEL-004
// Forms whose value the model does not state, each refused where it is
// written: a move, whose source is left as the library says; a conversion of
// the payload; a write through a payload reference; a payload that is not a
// scalar; and a variant whose alternatives repeat a type.
#include <optional>
#include <utility>
#include <variant>

struct Point {
    int x;
    int y;
};

verified int moved(std::optional<int> p)
    ensures (result == 1)
{
    std::optional<int> o = std::move(p);
    return 1;
}

verified int converted(int a)
    ensures (result == 1)
{
    std::optional<long> o = a;
    return 1;
}

verified int written_through(int a)
    ensures (result == 1)
{
    std::optional<int> o = a;
    *o = 5;
    return 1;
}

verified int structured(std::optional<Point> o)
    expects (o.has_value())
    ensures (result == 1)
{
    Point p = *o;
    return 1;
}

verified int repeated(std::variant<int, int> v, int a)
    ensures (result == 1)
{
    v.emplace<1>(a);
    return 1;
}
