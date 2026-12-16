// SPEC: CLASS-005, CLASS-016
// A `delete` destroys an object no place of the body holds, and dispatches
// where the destructor is virtual, so it is refused. A member's destructor runs
// after the body of its object's, so an object whose member has a destructor
// nothing verifies is refused there, and so is a local of its class. `Kept`
// verifies its member's, whose precondition its own body must establish.
struct Virtual {
    unsigned count;

    verified virtual ~Virtual() expects (count == 0u) {}
};

verified void deleted(Virtual* object)
    ensures (true) { delete object; }

struct Inner {
    unsigned count;

    ~Inner() {}
};

struct Outer {
    Inner inner;

    verified ~Outer()
        ensures (true)
    {
    }
};

verified unsigned outer_local(unsigned value)
    ensures (result == value)
{
    Outer outer{{value}};
    return outer.inner.count;
}

struct Lock {
    unsigned held;

    verified ~Lock()
        expects (held == 0u)
    {}
};

struct Kept {
    Lock lock;
    unsigned count;

    verified ~Kept()
        ensures (true)
    {
        count = 0u;
    }
};

int main() {
    return static_cast<int>(outer_local(0u));
}
