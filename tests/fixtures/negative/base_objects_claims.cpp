// SPEC: CLASS-015, CLASS-021, CONSTRUCT-148, CONSTRUCT-150, COVERAGE-053
// The claims of `fixtures/base_objects.cpp`, each made wrongly: the first base
// taken for the second one a callee wrote, the base a loop wrote or assigned
// through a cast read at the value it had before, the shared base of a diamond
// read at its old value, and a copy of a derived object taken for its first
// members instead of the copied base's. `negative/base_objects.sh` refuses each
// where it is written.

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

verified void mark(Right& base)
    ensures (base.right == 9u)
{
    base.right = 9u;
}

verified void copy_over(const Left& from, Right& to)
    ensures (to.right == old(from.left) && to.spare == old(to.spare))
{
    to.right = from.left;
}

verified unsigned spare_of(Right right)
    ensures (result == right.spare)
{
    return right.spare;
}

verified unsigned wrote_first(Both& both, unsigned value)
    ensures (result == value)
{
    set_right(both, value);
    return both.left;
}

verified unsigned wrote_next(Both& both, unsigned value)
    ensures (result == value)
{
    set_right(static_cast<Right&>(both), value);
    return both.spare;
}

verified unsigned wrote_nothing(Both& both, unsigned value)
    ensures (result == old(both.right))
{
    set_right(both, value);
    return both.right;
}

verified unsigned across(Both& both)
    ensures (result == old(both.left))
{
    copy_over(both, both);
    return both.spare;
}

verified unsigned unseen_call(Both& both, unsigned n)
    ensures (result == old(both.right))
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        mark(static_cast<Right&>(both));
        i = i + 1u;
    }
    return both.right;
}

verified unsigned unseen_assignment(Both& both, unsigned n)
    ensures (result == old(both.right))
{
    const Right right{9u, 9u};
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        static_cast<Right&>(both) = right;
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

verified void set_lower(Lower& base, unsigned value)
    ensures (base.root == value && base.lower == old(base.lower))
{
    base.root = value;
}

verified unsigned shared_root(Diamond& diamond, unsigned value)
    ensures (result == old(diamond.root))
{
    set_lower(diamond, value);
    return diamond.root;
}

verified unsigned assigned(const Both& both)
    ensures (result == both.left)
{
    Right right{};
    right = both;
    return right.right;
}

verified unsigned assigned_list(Right& right)
    ensures (result == 1u)
{
    right = Both{{1u}, {2u, 3u}, 4u};
    return right.right;
}

verified unsigned assigned_base(Both& both, const Right& right)
    ensures (result == old(right.right))
{
    static_cast<Right&>(both) = right;
    return both.left;
}

verified unsigned passed(const Both& both)
    ensures (result == both.right)
{
    return spare_of(both);
}

verified Right returned(const Both& both)
    ensures (result.right == both.left)
{
    return both;
}

verified unsigned copied_twice(const Both& both)
    ensures (result == both.left)
{
    const Right right = Both(both);
    return right.right;
}

namespace {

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
    ensures (result == 4u)
{
    return asked(square);
}

} // namespace

int main() {
    Square square;
    square.side = 1u;
    return static_cast<int>(kept(square)) - 4;
}
