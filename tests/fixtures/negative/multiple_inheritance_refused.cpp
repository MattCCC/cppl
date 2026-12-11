// SPEC: CLASS-015, CONSTRUCT-150, CONSTRUCT-151, CONTRACT-011
// Uses of multiple and virtual inheritance this implementation does not model,
// each refused by name where it is written: a class that is a base of another
// both virtually and otherwise, a base given a mem-initializer, a second base
// a callee may write, a class with data bases declaring a virtual function, a
// copy of a second base, and a second base's member function called on the
// derived object.

struct Root {
    unsigned root;
};

struct Shared : virtual Root {
    unsigned shared;
};

struct Direct : Root {
    unsigned direct;
};

struct Mixed : Shared, Direct {
    unsigned own;
};

verified unsigned mixed(const Mixed& value)
    ensures (result == value.own)
{
    return value.own;
}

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
};

struct Started : Left, Right {
    unsigned reading;

    verified explicit Started(unsigned value)
        ensures (reading == value) : Left{value}, reading(value) {}
};

verified void set_spare(Right& base, unsigned value)
    ensures (base.spare == value)
{
    base.spare = value;
}

verified unsigned written(Both& both)
    ensures (result == both.spare)
{
    set_spare(both, 1u);
    return both.spare;
}

struct Dispatched : Left, Right {
    virtual unsigned get() const {
        return left;
    }
};

verified unsigned dispatched(const Dispatched& value)
    ensures (result == value.right)
{
    return value.right;
}

verified unsigned sliced(const Both& both)
    ensures (result == both.right)
{
    const Right right = both;
    return right.right;
}

verified unsigned base_call(const Both& both)
    ensures (result == both.spare)
{
    return both.get_spare();
}

int main() {
    return 0;
}
