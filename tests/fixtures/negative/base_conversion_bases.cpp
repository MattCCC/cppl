// SPEC: CLASS-015, CONSTRUCT-148, CONSTRUCT-150
// A base is modeled only as members of its derived class: a base of a class
// declaring no virtual function, itself holding only data, a base subobject of
// it once, whose members' names are no other member's of the class. Each class
// below derives otherwise, so a member read through it is refused.
struct Plain {
    unsigned tag;
};

struct Shadow : Plain {
    unsigned tag;
};

verified unsigned shadowed(const Shadow& shadow)
    ensures (result == shadow.tag)
{
    return shadow.tag;
}

struct Other {
    unsigned tag;
};

struct Both : Plain, Other {
    unsigned extra;
};

verified unsigned both(const Both& value)
    ensures (result == value.extra)
{
    return value.extra;
}

struct Wrapper : Plain {
    unsigned wrapped;
};

struct Twice : Plain, Wrapper {
    unsigned extra;
};

verified unsigned twice(const Twice& value)
    ensures (result == value.extra)
{
    return value.extra;
}

struct Dynamic {
    unsigned tag;

    virtual unsigned get() const {
        return tag;
    }
};

struct FromDynamic : Dynamic {
    unsigned extra;
};

verified unsigned dynamic(const FromDynamic& value)
    ensures (result == value.extra)
{
    return value.extra;
}

struct Built {
    unsigned tag;

    Built() : tag(0u) {}
};

struct FromBuilt : Built {
    unsigned extra;
};

verified unsigned built(const FromBuilt& value)
    ensures (result == value.extra)
{
    return value.extra;
}

int main() {
    return 0;
}
