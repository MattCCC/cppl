// SPEC: CLASS-015, CONSTRUCT-065, CONSTRUCT-074, CONSTRUCT-149, DEFINEDBEHAVIOR-017, EXPR-025
// Downcasts, dynamic_casts and typeid this implementation does not model,
// each refused by name where it is written: a downcast of an object whose
// dynamic type is its own class, not the one cast to, whose behavior is
// undefined; one of an object reached through a reference, which may be a base
// subobject of an object of any class deriving from its own; one of a
// pointer; a dynamic_cast of such an object, of a pointer, and of an object
// whose dynamic type is known and not the class cast to, which throws; one of
// an object of a polymorphic class with a virtual base, which is not
// decomposed; and a typeid.

#include <typeinfo>

struct Base {
    unsigned tag;
};

struct Derived : Base {
    unsigned extra;
};

verified unsigned undefined(Base base)
    ensures (result == result)
{
    return static_cast<const Derived&>(base).extra;
}

verified unsigned unknown(const Base& base)
    ensures (result == result)
{
    return static_cast<const Derived&>(base).extra;
}

verified unsigned pointer(const Base& base)
    ensures (result == result)
{
    return static_cast<const Derived*>(&base)->extra;
}

struct Shape {
    virtual unsigned sides() const = 0;
};

struct Square : Shape {
    unsigned side;

    unsigned sides() const override {
        return 4u;
    }
};

struct Circle : Shape {
    unsigned radius;

    unsigned sides() const override {
        return 0u;
    }
};

verified unsigned dynamic_unknown(const Shape& shape)
    ensures (result == result)
{
    return dynamic_cast<const Square&>(shape).side;
}

verified bool dynamic_pointer(const Shape& shape)
    ensures (result == result)
{
    return dynamic_cast<const Square*>(&shape) != nullptr;
}

verified unsigned dynamic_throws(Circle circle)
    ensures (result == result)
{
    return dynamic_cast<const Square&>(static_cast<const Shape&>(circle)).side;
}

struct Shared : virtual Shape {
    unsigned side;

    unsigned sides() const override {
        return 4u;
    }
};

verified unsigned dynamic_polymorphic(Shared shared)
    ensures (result == result)
{
    return dynamic_cast<const Shared&>(static_cast<const Shape&>(shared)).side;
}

verified bool same_type(unsigned x, unsigned y)
    ensures (result == result)
{
    return typeid(x) == typeid(y);
}

int main() {
    return 0;
}
