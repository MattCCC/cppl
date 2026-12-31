// SPEC: CLASS-014, CLASS-016, CONTRACT-014
// Calls through a base, hidden members, and what an override may promise.

namespace {

struct Shape {
    virtual ~Shape() = default;

    virtual verified unsigned sides() const
        ensures (result <= 10u)
    {
        return 0u;
    }
};

struct Triangle : Shape {
    verified unsigned sides() const override
        ensures (result == 3u)
    {
        return 3u;
    }
};

} // namespace

// The caller knows the contract of the base alone.
verified unsigned true_through_the_base(const Shape& s)
    ensures (result <= 10u)
{
    return s.sides();
}

verified unsigned false_through_the_base_is_the_base(const Shape& s)
    ensures (result == 0u)
{
    return s.sides();
}

verified unsigned true_object_of_the_derived_class()
    ensures (result == 3u)
{
    const Triangle t;
    return t.sides();
}

verified unsigned true_qualified_call_is_not_virtual()
    ensures (result <= 10u)
{
    const Triangle t;
    return t.Shape::sides();
}

verified unsigned false_qualified_call_dispatches()
    ensures (result == 3u)
{
    const Triangle t;
    return t.Shape::sides();
}

struct Base {
    unsigned value = 1u;

    verified unsigned read() const
        ensures (result == value)
    {
        return value;
    }
};

struct Hiding : Base {
    unsigned value = 2u;

    verified unsigned read() const
        ensures (result == value)
    {
        return value;
    }
};

verified unsigned true_hiding_member()
    ensures (result == 2u)
{
    const Hiding h;
    return h.read();
}

verified unsigned true_member_of_the_base()
    ensures (result == 1u)
{
    const Hiding h;
    const Base& b = h;
    return b.read();
}

verified unsigned false_hidden_function_is_virtual()
    ensures (result == 2u)
{
    const Hiding h;
    const Base& b = h;
    return b.read();
}

verified unsigned true_slicing_keeps_the_base_part()
    ensures (result == 1u)
{
    const Hiding h;
    const Base b = h;
    return b.value;
}

// A copy of the derived object is sliced as the object itself is.
verified unsigned true_slicing_a_copy_keeps_the_base_part()
    ensures (result == 1u)
{
    const Hiding h;
    const Base b{Hiding{h}};
    return b.value;
}

verified unsigned false_slicing_a_copy_keeps_the_derived_part()
    ensures (result == 2u)
{
    const Hiding h;
    const Base b{Hiding{h}};
    return b.value;
}
