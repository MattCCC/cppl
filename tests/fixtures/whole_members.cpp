// SPEC: CONSTRUCT-111, CONSTRUCT-112, CLASS-015, CONTRACT-011
// A member, an element or a base of an aggregate given an object of its own
// type holds what that object does: a local or a parameter it copies, an object
// a verified constructor makes, or one a call returns. Braces left out of a
// member start with the element, not with what it holds.
struct Point {
    unsigned x;
    unsigned y;
};

struct Box {
    Point corner;
    unsigned size;
};

struct Frame {
    Box box;
    unsigned border;
};

struct Marked : Point {
    unsigned mark;
};

struct Span {
    unsigned low;
    unsigned high;

    verified Span(unsigned from, unsigned length)
        expects (from <= 100u && length <= 100u)
        ensures (low == from && high == from + length)
        : low(from), high(from + length)
    {}
};

struct Row {
    Span span;
    unsigned index;
};

verified Point shifted(Point point)
    expects (point.x < 100u)
    ensures (result.x == point.x + 1u && result.y == point.y)
{
    return Point{point.x + 1u, point.y};
}

verified unsigned copied(Point point)
    ensures (result == point.y)
{
    const Box box{point, 3u};
    const Frame frame{{{point}, 4u}, 5u};
    return frame.box.corner.y == box.corner.y ? box.corner.y : 0u;
}

verified unsigned copies_apart(Point point)
    ensures (result == point.x)
{
    Point other = point;
    const Box box{other, 3u};
    other.x = 7u;
    return box.corner.x;
}

verified unsigned elements(Point first, Point second)
    ensures (result == second.x)
{
    const Point points[2] = {first, second};
    return points[1].x;
}

verified unsigned constructed(unsigned at)
    expects (at <= 50u)
    ensures (result == at + 2u)
{
    const Span spans[2] = {Span(at, 1u), Span(at, 2u)};
    const Row row{Span{at, 3u}, 1u};
    return row.span.low == spans[0].low ? spans[1].high : 0u;
}

verified unsigned returned(Point point)
    expects (point.x < 100u)
    ensures (result == point.x + 1u)
{
    const Box box{shifted(point), 1u};
    return box.corner.x;
}

verified unsigned base(Point point)
    ensures (result == point.y)
{
    const Marked marked{point, 1u};
    return marked.y;
}

verified unsigned left_out(Point point)
    ensures (result == 2u)
{
    const Frame frame{point, 2u, 3u};
    return frame.box.size;
}

int main() {
    const Point point{1u, 2u};
    const bool agree = copied(point) == 2u && copies_apart(point) == 1u && elements(point, Point{5u, 6u}) == 5u &&
                       constructed(4u) == 6u && returned(point) == 2u && base(point) == 2u && left_out(point) == 2u;
    return agree ? 0 : 1;
}
