// SPEC: CLASS-015, CONSTRUCT-150, CONSTRUCT-151, COVERAGE-053, COVERAGE-054
// Multiple and virtual inheritance. A class whose bases each hold only data,
// none of them a base subobject of it twice, holds every base's members as its
// own: each virtual base's once and first, in the order the most-derived class
// initializes them, then each other base's in the order Clang lays the bases
// out, then its own. So a member of any base is read and written through a
// derived object, by the derived class's member functions and constructors
// too; a derived object converts to a reference to any of its bases, whose
// members are the object's own; an aggregate initializer gives each base
// braces of its own, in the order the bases are declared, and value-initializes
// a base it leaves out; and a virtual base reached along two paths is one
// subobject, so what is written along one is read along the other. A member
// function of any base is called on the derived object, a constructor
// initializes a base from braces in its mem-initializers, and a class declaring
// a virtual function holds its nonvirtual bases' members as any other does.
// Every claim here is proven; `negative/multiple_inheritance_claims.cpp` claims each
// of them wrongly, and `negative/multiple_inheritance.sh` refuses those claims
// and every form this does not model.

#include <cstdio>

struct Left {
    unsigned left;
};

struct Right {
    unsigned right;
    unsigned spare;

    verified unsigned get_spare() const
        ensures (result == spare)
    {
        return spare;
    }
};

struct Both : Left, Right {
    unsigned own;

    verified unsigned get_right() const
        ensures (result == right)
    {
        return right;
    }

    verified void set_left(unsigned value)
        ensures (left == value && right == old(right) && spare == old(spare) && own == old(own))
    {
        left = value;
    }
};

verified unsigned left_of(const Left& base)
    ensures (result == base.left)
{
    return base.left;
}

verified unsigned right_of(const Right& base)
    expects (base.right < 1000u && base.spare < 1000u)
    ensures (result == base.right + base.spare)
{
    return base.right + base.spare;
}

// Each base of one object, handed on as the base it is.
verified unsigned both_sides(const Both& both)
    expects (both.left < 1000u && both.right < 1000u && both.spare < 1000u)
    ensures (result == both.left + both.right + both.spare)
{
    return left_of(both) + right_of(both);
}

// A cast to the second base names its members, not the first's.
verified unsigned second_cast(const Both& both)
    ensures (result == both.spare)
{
    return static_cast<const Right&>(both).spare;
}

// A derived object passed by value, which the body reads as the parameter it
// is rather than member by member, handed on as its second base: the base's
// members are the object's where they stand, not its first ones.
verified unsigned by_value(Both both)
    expects (both.right < 1000u && both.spare < 1000u)
    ensures (result == both.right + both.spare)
{
    return right_of(both);
}

// Each base from braces of its own, in the order the bases are declared, then
// the class's own members; a base left out is value-initialized, as a member
// left out is.
verified unsigned built(unsigned x)
    expects (x < 100u)
    ensures (result == x + 9u)
{
    const Both both{{x}, {4u, 5u}, 0u};
    return both.left + right_of(both) + both.own;
}

verified unsigned partly(unsigned x)
    ensures (result == x)
{
    const Both both{{x}};
    return both.left + both.right + both.spare + both.own;
}

// A member function writing a base's member, and one reading another's.
verified unsigned written(unsigned x)
    expects (x < 100u)
    ensures (result == x + 5u)
{
    Both both{{0u}, {5u, 0u}, 0u};
    both.set_left(x);
    return both.left + both.get_right();
}

// A constructor of a derived class: a base it gives no initializer of its
// own is default-initialized, so a base's member holds its default member
// initializer.
struct Tagged {
    unsigned tag = 7u;
};

struct Meter : Tagged, Right {
    unsigned reading;

    verified explicit Meter(unsigned value)
        ensures (reading == value && tag == 7u)
        : reading(value)
    {}
};

verified unsigned metered(unsigned x)
    expects (x < 1000u)
    ensures (result == x + 7u)
{
    const Meter meter(x);
    return meter.reading + meter.tag;
}

// Each base from its own braces in the mem-initializers.
struct Started : Left, Right {
    unsigned reading;

    verified explicit Started(unsigned value)
        ensures (reading == value && left == value && right == 3u && spare == 4u)
        : Left{value}, Right{3u, 4u}, reading(value)
    {}
};

verified unsigned started(unsigned x)
    expects (x < 1000u)
    ensures (result == x + x + 7u)
{
    const Started object(x);
    return object.reading + object.left + object.right + object.spare;
}

// A second base's member function, run on that base's members.
verified unsigned second_call(const Both& both)
    ensures (result == both.spare)
{
    return both.get_spare();
}

// A virtual function adds no member of its own.
struct Dispatched : Left, Right {
    virtual unsigned get() const {
        return left;
    }
};

verified unsigned dispatched(const Dispatched& value)
    expects (value.left < 1000u && value.right < 1000u)
    ensures (result == value.left + value.right)
{
    return value.left + value.right;
}

// A virtual base reached along two paths is one subobject.
struct Root {
    unsigned root;
};

struct Upper : virtual Root {
    unsigned upper;
};

struct Lower : virtual Root {
    unsigned lower;
};

struct Diamond : Upper, Lower {
    unsigned own;

    verified void set_root(unsigned value)
        ensures (root == value && upper == old(upper) && lower == old(lower) && own == old(own))
    {
        root = value;
    }
};

verified unsigned root_up(const Upper& upper)
    ensures (result == upper.root)
{
    return upper.root;
}

verified unsigned root_down(const Lower& lower)
    ensures (result == lower.root)
{
    return lower.root;
}

// Written once, read along each path.
verified unsigned shared_root(Diamond& diamond, unsigned value)
    expects (value < 1000u)
    ensures (result == value + value && diamond.root == value)
{
    diamond.set_root(value);
    return root_up(diamond) + root_down(diamond);
}

// A class with a virtual base is no aggregate: `Diamond d{}` and `Diamond()`
// value-initialize it, every member zero, and a copy of it copies the shared
// base once.
verified unsigned fresh(unsigned x)
    expects (x < 1000u)
    ensures (result == x)
{
    Diamond diamond{};
    diamond.lower = x;
    const Diamond copy = diamond;
    const Diamond blank = Diamond();
    return copy.root + copy.lower + copy.own + blank.upper;
}

int main() {
    Both both{{2u}, {3u, 4u}, 5u};
    std::printf("%u %u %u %u %u %u\n", both_sides(both), second_cast(both), by_value(both), built(1u), partly(6u),
                written(8u));
    Diamond diamond{};
    diamond.upper = 1u;
    diamond.lower = 2u;
    std::printf("%u %u %u\n", metered(3u), shared_root(diamond, 9u), fresh(11u));
    std::printf("%u %u %u\n", root_up(diamond), root_down(diamond), diamond.root);
    Dispatched polymorphic{};
    polymorphic.left = 6u;
    polymorphic.right = 8u;
    std::printf("%u %u %u\n", started(2u), second_call(both), dispatched(polymorphic));
    return 0;
}
