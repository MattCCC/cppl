// SPEC: CLASS-006, COVERAGE-024, CLASS-014, CLASS-016, TUBOUND-001
// A virtual call dispatches on the object's dynamic type, so the static type's
// contract describes it only when every override it may run is checked. This
// class has external linkage and neither it nor the function is final, so
// another translation unit may override it: the dispatched call is refused.
// Qualifying the name selects one body, whose own contract describes the call,
// so that call is verified; an unverified virtual function's is refused like
// any other unverified call's.
struct Shape {
    unsigned sides;

    virtual ~Shape() = default;

    virtual verified unsigned count() const
        ensures (result == sides)
    {
        return sides;
    }

    virtual unsigned plain() const {
        return sides;
    }

    verified unsigned dispatched() const
        ensures (result == sides)
    {
        return count();
    }

    verified unsigned qualified() const
        ensures (result == sides)
    {
        return Shape::count();
    }

    verified unsigned unverified() const
        ensures (result == sides)
    {
        return Shape::plain();
    }
};

int main() {
    Shape shape;
    shape.sides = 3u;
    return static_cast<int>(shape.dispatched() + shape.qualified() + shape.unverified());
}
