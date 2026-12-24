// A structured binding names a part of an object. Written `auto`, that object is
// a copy and the names are its parts; written `auto&`, it is the one that was
// bound ([dcl.struct.bind]).
//
// SPEC: STORAGE-002, CONSTRUCT-109, CONSTRUCT-112

namespace bindings {

struct Point {
    unsigned x;
    unsigned y;
};

struct Line {
    Point from;
    Point to;
};

verified unsigned true_names_the_parts(Point p)
    expects (p.x < 100u && p.y < 100u)
    ensures (result == p.x + p.y)
{
    const auto [x, y] = p;
    return x + y;
}

verified unsigned false_names_them_in_the_other_order(Point p)
    expects (p.x < 100u && p.y < 100u)
    ensures (result == p.y)
{
    const auto [x, y] = p;
    return x;
}

// A copy: the object does not change with it, nor it with the object.
verified void true_copy_leaves_the_object(Point& p)
    ensures (p.x == old(p.x) && p.y == old(p.y))
{
    auto [x, y] = p;
    x = 0u;
    y = x;
}

verified void false_copy_writes_the_object(Point& p)
    ensures (p.x == 0u)
{
    auto [x, y] = p;
    x = 0u;
    y = x;
}

verified unsigned true_copy_keeps_the_value(Point& p)
    ensures (result == old(p.x))
{
    const auto [x, y] = p;
    p.x = y;
    return x;
}

verified void true_reference_writes_the_object(Point& p)
    ensures (p.x == 7u && p.y == old(p.y))
{
    auto& [x, y] = p;
    x = 7u;
}

verified unsigned true_reference_sees_the_write(Point& p)
    ensures (result == 7u)
{
    const auto& [x, y] = p;
    p.x = 7u;
    return x;
}

verified unsigned false_reference_keeps_the_value(Point& p)
    ensures (result == old(p.x))
{
    const auto& [x, y] = p;
    p.x = 7u;
    return x;
}

verified void true_exchanges_through_names(Point& p)
    ensures (p.x == old(p.y) && p.y == old(p.x))
{
    auto& [x, y] = p;
    const unsigned kept = x;
    x = y;
    y = kept;
}

verified unsigned true_elements_of_an_array()
    ensures (result == 6u)
{
    const unsigned a[3] = {1u, 2u, 3u};
    const auto [first, second, third] = a;
    return first + second + third;
}

verified unsigned true_parts_of_parts(Line l)
    expects (l.from.x < 100u && l.to.y < 100u)
    ensures (result == l.from.x + l.to.y)
{
    const auto& [from, to] = l;
    const auto& [x, unused_y] = from;
    const auto& [unused_x, y] = to;
    return x + y;
}

verified unsigned false_parts_of_the_other_part(Line l)
    expects (l.from.x < 100u && l.to.y < 100u)
    ensures (result == l.from.x + l.to.y)
{
    const auto& [from, to] = l;
    const auto& [x, unused_y] = to;
    const auto& [unused_x, y] = to;
    return x + y;
}

} // namespace bindings
