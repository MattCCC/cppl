// SPEC: CLASS-015, CONSTRUCT-150, CONSTRUCT-151, COVERAGE-053, COVERAGE-054
// The claims of `fixtures/multiple_inheritance.cpp`, each made wrongly: a
// member of one base taken for another's, a base handed on or cast to taken
// for the first, elements taken for other bases than C++ gives them to, a base
// left out taken for anything but value-initialized, a base a constructor
// leaves default-initialized read, the shared base of a diamond taken for
// two, a base a mem-initializer gives braces taken for another, a second base's
// member function taken to read the first, and a member of a class declaring a
// virtual function taken for another base's. `negative/multiple_inheritance.sh` refuses each where it is written.

struct Left {
    unsigned left;
};

struct Right {
    unsigned right;
    unsigned spare;
};

struct Both : Left, Right {
    unsigned own;

    verified unsigned get_right() const
        ensures (result == left)
    {
        return right;
    }
};

verified unsigned right_first(const Right& base)
    ensures (result == base.right)
{
    return base.right;
}

verified unsigned second_side(const Both& both)
    ensures (result == both.left)
{
    return right_first(both);
}

verified unsigned second_cast(const Both& both)
    ensures (result == both.right)
{
    return static_cast<const Right&>(both).spare;
}

verified unsigned built(unsigned x)
    ensures (result == x)
{
    const Both both{{1u}, {x, 5u}, 0u};
    return both.left;
}

verified unsigned partly(unsigned x)
    ensures (result == 1u)
{
    const Both both{{x}};
    return both.right;
}

struct Meter : Left {
    unsigned reading;

    verified explicit Meter(unsigned value)
        ensures (reading == value) : reading(value) {}
};

verified unsigned unread(unsigned x)
    ensures (true)
{
    const Meter meter(x);
    return meter.left;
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

    verified void set_root(unsigned value)
        ensures (root == value && upper == old(upper) && lower == old(lower) && own == old(own))
    {
        root = value;
    }
};

verified unsigned root_down(const Lower& lower)
    ensures (result == lower.root)
{
    return lower.root;
}

verified unsigned unshared(Diamond& diamond, unsigned value)
    ensures (result == diamond.upper)
{
    diamond.set_root(value);
    return root_down(diamond);
}

verified unsigned fresh()
    ensures (result == 1u)
{
    const Diamond diamond{};
    return diamond.root;
}

verified unsigned blank()
    ensures (result == 1u)
{
    const Diamond diamond = Diamond();
    return diamond.lower;
}

verified unsigned by_value(Both both)
    ensures (result == both.left)
{
    return right_first(both);
}

struct Counted {
    unsigned count;

    verified unsigned get_count() const
        ensures (result == count)
    {
        return count;
    }
};

struct Started : Left, Counted {
    unsigned reading;

    verified explicit Started(unsigned value)
        ensures (left == value && count == value) : Left{value}, Counted{3u}, reading(value) {}
};

struct Paired : Left, Counted {
    unsigned own;
};

verified unsigned second_call(const Paired& paired)
    ensures (result == paired.left)
{
    return paired.get_count();
}

struct Dispatched : Left, Right {
    virtual unsigned get() const {
        return left;
    }
};

verified unsigned dispatched(const Dispatched& value)
    ensures (result == value.left)
{
    return value.right;
}

int main() {
    return 0;
}
