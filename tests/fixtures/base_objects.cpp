// SPEC: CLASS-015, CLASS-021, CONSTRUCT-148, CONSTRUCT-150, COVERAGE-053
// A base subobject as an object of its own. A callee handed a derived object as
// one of its bases, implicitly or by a cast, writes that base's members and no
// others, wherever the base stands in the object; two bases of one object may
// be handed to one call; and a virtual base shared by two bases is written
// through either. A copy of a derived object into an object of a base's class,
// by initialization, assignment, argument or return, takes that base's members
// alone. Every claim here is proven; `negative/base_objects_claims.cpp` claims
// the wrong member of each, and `negative/base_objects.sh` refuses it.

#include <cstdio>

struct Left {
    unsigned left;
};

struct Right {
    unsigned right;
    unsigned spare;
};

struct Both : Left, Right {
    unsigned own;
};

verified void set_right(Right& base, unsigned value)
    ensures (base.right == value && base.spare == old(base.spare))
{
    base.right = value;
}

// The second base, handed on implicitly and by a cast: its members are not the
// object's first ones, and the members of neither base nor class change but
// those the callee writes.
verified void write_second(Both& both, unsigned value)
    ensures (both.right == value && both.left == old(both.left) && both.spare == old(both.spare) &&
             both.own == old(both.own))
{
    set_right(both, value);
}

verified void write_cast(Both& both, unsigned value)
    ensures (both.right == value && both.left == old(both.left) && both.spare == old(both.spare) &&
             both.own == old(both.own))
{
    set_right(static_cast<Right&>(both), value);
}

verified unsigned write_local(unsigned x)
    expects (x < 100u)
    ensures (result == x + 7u)
{
    Both both{{1u}, {2u, 3u}, 3u};
    set_right(both, x);
    return both.left + both.right + both.spare + both.own;
}

// Two bases of one object in one call: the one the callee reads keeps its
// value, which no write to the other reaches.
verified void copy_over(const Left& from, Right& to)
    ensures (to.right == old(from.left) && to.spare == old(to.spare))
{
    to.right = from.left;
}

verified unsigned across(unsigned x)
    expects (x < 100u)
    ensures (result == x + x)
{
    Both both{{x}, {0u, 0u}, 0u};
    copy_over(both, both);
    return both.left + both.right;
}

// A loop whose body writes a base through a cast.
verified void advance(Right& base)
    expects (base.right < 1000u)
    ensures (base.right == old(base.right) + 1u && base.spare == old(base.spare))
{
    base.right = base.right + 1u;
}

verified unsigned counted(unsigned n)
    expects (n < 100u)
    ensures (result == n)
{
    Both both{{0u}, {0u, 0u}, 0u};
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n && both.right == i)
        decreases (n - i)
    {
        advance(static_cast<Right&>(both));
        i = i + 1u;
    }
    return both.right;
}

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
};

verified void set_root(Root& base, unsigned value)
    ensures (base.root == value)
{
    base.root = value;
}

verified void set_lower(Lower& base, unsigned value)
    ensures (base.root == value && base.lower == old(base.lower))
{
    base.root = value;
}

// The shared base of a diamond, written through the base that shares it and
// through a path of two conversions, and read as the object's one member.
verified unsigned shared_root(Diamond& diamond, unsigned value)
    ensures (result == value && diamond.upper == old(diamond.upper) && diamond.lower == old(diamond.lower) &&
             diamond.own == old(diamond.own))
{
    set_lower(diamond, value);
    return diamond.root;
}

verified unsigned along_upper(Diamond& diamond, unsigned value)
    ensures (result == value && diamond.lower == old(diamond.lower))
{
    set_root(static_cast<Upper&>(diamond), value);
    return diamond.root;
}

// A copy of a base is an object of its own, which holds that base's members.
verified unsigned sliced(const Both& both)
    ensures (result == both.right)
{
    const Right right = both;
    return right.right;
}

verified unsigned assigned(const Both& both)
    ensures (result == both.spare)
{
    Right right{};
    right = both;
    return right.spare;
}

// An assignment to a base of an object leaves the rest of the object.
verified void assign_base(Both& both, const Right& right)
    ensures (both.right == old(right.right) && both.spare == old(right.spare) && both.left == old(both.left) &&
             both.own == old(both.own))
{
    static_cast<Right&>(both) = right;
}

verified unsigned spare_of(Right right)
    ensures (result == right.spare)
{
    return right.spare;
}

verified unsigned passed(const Both& both)
    ensures (result == both.spare)
{
    return spare_of(both);
}

verified Right returned(const Both& both)
    ensures (result.right == both.right && result.spare == both.spare)
{
    return both;
}

verified unsigned cast_value(const Both& both)
    ensures (result == both.right)
{
    return static_cast<Right>(both).right;
}

// A base of a copy of the whole object.
verified unsigned copied_twice(const Both& both)
    ensures (result == both.right)
{
    const Right right = Both(both);
    return right.right;
}

namespace {

// A base with no members: a callee handed it has none of the object's to write.
struct Shape {
    virtual ~Shape() = default;

    virtual verified unsigned sides() const
        ensures (result >= 3u) = 0;
};

struct Square : Shape {
    unsigned side;

    verified unsigned sides() const override
        ensures (result == 4u)
    {
        return 4u;
    }
};

verified unsigned asked(Shape& shape)
    ensures (result >= 3u)
{
    return shape.sides();
}

verified unsigned kept(Square& square)
    ensures (result >= 3u && square.side == old(square.side))
{
    return asked(square);
}

} // namespace

int main() {
    Both both{{1u}, {2u, 3u}, 4u};
    write_second(both, 5u);
    std::printf("%u %u %u %u\n", both.left, both.right, both.spare, both.own);
    write_cast(both, 6u);
    std::printf("%u %u %u %u\n", both.left, both.right, both.spare, both.own);
    std::printf("%u %u %u\n", write_local(8u), across(9u), counted(10u));

    Diamond diamond{};
    diamond.lower = 2u;
    std::printf("%u %u %u\n", shared_root(diamond, 7u), along_upper(diamond, 8u), diamond.lower);

    std::printf("%u %u %u\n", sliced(both), assigned(both), passed(both));
    assign_base(both, Right{11u, 12u});
    std::printf("%u %u %u %u\n", both.left, both.right, both.spare, both.own);
    const Right right = returned(both);
    std::printf("%u %u %u %u\n", right.right, right.spare, cast_value(both), copied_twice(both));

    Square square;
    square.side = 13u;
    std::printf("%u %u\n", kept(square), square.side);
    return 0;
}
