// SPEC: CLASS-015, CLASS-022, CLASS-023, CLASS-024, CONSTRUCT-148, CONSTRUCT-150, DEFINEDBEHAVIOR-010
struct Base {
    unsigned tag;
};

struct Derived : Base {
    unsigned tag;
};

verified unsigned confused(Derived object)
    ensures (result == object.tag)
{
    return object.Base::tag;
}

struct Right {
    unsigned tag;
};

struct Both : Base, Right {};

verified unsigned overwritten(unsigned left, unsigned right)
    ensures (result == 11u)
{
    Both object{{left}, {right}};
    object.Base::tag = 11u;
    return object.Right::tag;
}

verified unsigned offset(unsigned left, unsigned right)
    ensures (result == left)
{
    const Both object{{left}, {right}};
    const Right& part = object;
    return part.tag;
}

struct Partial : Base {
    unsigned tag;
    verified explicit Partial(unsigned n)
        ensures (tag == n) : tag(n) {}
};

verified unsigned uninitialized()
    ensures (result == 1u)
{
    const Partial object(1u);
    return object.Base::tag;
}
