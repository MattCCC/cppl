// SPEC: CLASS-015, CONSTRUCT-065, CONSTRUCT-149, DEFINEDBEHAVIOR-017
// The claims of `fixtures/downcasts.cpp`, each made wrongly: the object a
// downcast designates taken for its base, for the subobject of another class
// or for another member. `negative/downcasts.sh` refuses each where it is
// written.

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

verified unsigned from_local(unsigned x)
    ensures (result == x)
{
    const Derived derived{{x}, 1u};
    return static_cast<const Derived&>(static_cast<const Base&>(derived)).extra;
}

verified unsigned from_parameter(Further further)
    ensures (result == further.more)
{
    return static_cast<const Derived&>(static_cast<const Base&>(further)).extra;
}

verified unsigned from_member(const Holder& holder)
    ensures (result == holder.count)
{
    return static_cast<const Derived&>(static_cast<const Base&>(holder.held)).extra;
}

verified unsigned from_reference(const Further& further)
    ensures (result == further.tag)
{
    return static_cast<const Derived&>(static_cast<const Base&>(further)).extra;
}

verified unsigned c_style(Further further)
    ensures (result == further.extra)
{
    return ((const Further&)(const Base&)further).more;
}

verified unsigned dynamic_up(const Further& further)
    ensures (result == further.extra)
{
    return dynamic_cast<const Base&>(further).tag;
}

int main() {
    return 0;
}
