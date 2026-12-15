// SPEC: CLASS-015, CONSTRUCT-065, CONSTRUCT-149, DEFINEDBEHAVIOR-017
// Downcasts. A cast of a base to a reference to a class derived from it is
// defined only where the object the base belongs to has that class or one
// deriving from it as its dynamic type. Where the object the cast converts,
// beneath its conversions to bases, is of the class cast to or of one deriving
// from it, its dynamic type is too, whether it is a local, a parameter, a
// member or an object a reference names: the cast designates that object, or
// its subobject of the class cast to, read as the conversion to a base reads
// it. A `dynamic_cast` to a reference to a base tests nothing and is that
// conversion, and one down an object of a polymorphic class whose dynamic type
// is the class cast to designates that object. Every claim here is proven; `negative/downcasts_claims.cpp`
// claims each of them wrongly, and `negative/downcasts.sh` refuses those
// claims and every downcast whose object's dynamic type is not known here to
// be the class cast to.

#include <cstdio>

struct Base {
    unsigned tag;
};

struct Derived : Base {
    unsigned extra;
};

struct Further : Derived {
    unsigned more;
};

struct Holder {
    Derived held;
    unsigned count;
};

// A local's dynamic type is its own class.
verified unsigned from_local(unsigned x)
    ensures (result == x)
{
    const Derived derived{{1u}, x};
    return static_cast<const Derived&>(static_cast<const Base&>(derived)).extra;
}

// So is a parameter's passed by value; a cast to a class it derives from
// designates the subobject of that class.
verified unsigned from_parameter(Further further)
    ensures (result == further.extra)
{
    return static_cast<const Derived&>(static_cast<const Base&>(further)).extra;
}

// A member is no base subobject of any object, whatever object holds it.
verified unsigned from_member(const Holder& holder)
    ensures (result == holder.held.extra)
{
    return static_cast<const Derived&>(static_cast<const Base&>(holder.held)).extra;
}

// A reference names an object of its class or of one deriving from it.
verified unsigned from_reference(const Further& further)
    ensures (result == further.extra)
{
    return static_cast<const Derived&>(static_cast<const Base&>(further)).extra;
}

// A C-style cast is the same static_cast.
verified unsigned c_style(Further further)
    ensures (result == further.more)
{
    return ((const Further&)(const Base&)further).more;
}

// A dynamic_cast to a reference to a base is the conversion to the base.
verified unsigned dynamic_up(const Further& further)
    ensures (result == further.tag)
{
    return dynamic_cast<const Base&>(further).tag;
}

// A parameter passed by value has its own class as its dynamic type, so the
// dynamic_cast back to it succeeds.
struct Shape {
    virtual unsigned sides() const = 0;
};

struct Square : Shape {
    unsigned side;

    unsigned sides() const override {
        return 4u;
    }
};

verified unsigned dynamic_polymorphic(Square square)
    ensures (result == square.side)
{
    return dynamic_cast<const Square&>(static_cast<const Shape&>(square)).side;
}

int main() {
    const Further further{{{1u}, 2u}, 3u};
    const Holder holder{{{4u}, 5u}, 6u};
    std::printf("%u %u %u %u %u %u\n", from_local(7u), from_parameter(further), from_member(holder),
                from_reference(further), c_style(further), dynamic_up(further));
    Square square;
    square.side = 9u;
    std::printf("%u\n", dynamic_polymorphic(square));
    return 0;
}
