// A virtual call runs the function of the object's own class, except in a
// constructor, where the object is still of the class being built, and in a
// call that names a class. An object copied into a base is a base.
//
// SPEC: CLASS-016, CLASS-017, CONTRACT-014, CONSTRUCT-059, CONSTRUCT-146

namespace {

struct Shape {
    verified virtual unsigned sides() const
        ensures (result <= 4u)
    {
        return 0u;
    }
    virtual ~Shape() = default;
    Shape() = default;
    Shape(const Shape&) = default;
};

struct Square final : Shape {
    verified unsigned sides() const override
        ensures (result == 4u)
    {
        return 4u;
    }
};

struct Triangle final : Shape {
    verified unsigned sides() const override
        ensures (result == 3u)
    {
        return 3u;
    }
};

verified unsigned true_known_class()
    ensures (result == 4u)
{
    const Square s;
    return s.sides();
}

verified unsigned true_any_shape(const Shape& s)
    ensures (result <= 4u)
{
    return s.sides();
}

verified unsigned false_any_shape_is_the_base(const Shape& s)
    ensures (result == 0u)
{
    return s.sides();
}

verified unsigned true_named_class(const Shape& s)
    ensures (result <= 4u)
{
    return s.Shape::sides();
}

verified unsigned true_seen_through_the_base()
    ensures (result <= 4u)
{
    const Triangle t;
    const Shape& s = t;
    return s.sides();
}

verified unsigned false_seen_through_the_base()
    ensures (result == 0u)
{
    const Triangle t;
    const Shape& s = t;
    return s.sides();
}

// The copy is a Shape: nothing of the triangle is left.
verified unsigned false_copy_keeps_its_class()
    ensures (result == 3u)
{
    const Triangle t;
    const Shape s = t;
    return s.sides();
}

} // namespace
