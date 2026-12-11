// SPEC: CLASS-005, CLASS-016
// A virtual destructor may run in place of a base's when an object is
// destroyed through the base, and a member's destructor runs after the body of
// its object's: neither destruction is modeled, and a local of such a class is
// refused at its member.
struct Virtual {
    unsigned count;

    verified virtual ~Virtual()
        expects (count == 0u)
    {
    }
};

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

int main() {
    return static_cast<int>(outer_local(0u));
}
