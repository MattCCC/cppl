// SPEC: CLASS-005, CLASS-015
// Braced functional casts of a class with a destructor everywhere but a
// local's initializer, attacked (SPEC.md CLASS-005, CLASS-015). A member read
// of a temporary, a discarded temporary, a temporary assigned to a local, the
// left operand of a comma, the arms of a conditional, a `const` reference
// extending a temporary, a cast whose member is another cast's member, a copy
// of a local, an init-statement's local, a function returning a list and its
// caller, and a refinement of the class: each destroys an object where nothing
// models the destructor running, and each is refused by name, before any claim
// is weighed. A member of an outer aggregate is destroyed with it, and `outer`
// is refused because it leaves that member held. The forms the
// language does model are in `destructor_casts_adversarial.cpp`.

struct Lock {
    unsigned held;

    verified ~Lock()
        expects (held == 0u)
    {}
};

struct Outer {
    Lock inner;
    unsigned x;
};

verified unsigned temp_member(unsigned v)
    ensures (result == 1u)
{
    const unsigned h = Lock{1u}.held;
    return h;
}

verified unsigned temp_statement(unsigned v)
    ensures (result == v)
{
    static_cast<void>(Lock{1u});
    return v;
}

verified unsigned assign_temp(unsigned v)
    ensures (result == v)
{
    Lock lock{0u};
    lock = Lock{1u};
    lock.held = 0u;
    return v;
}

verified unsigned comma_temp(unsigned v)
    ensures (result == v)
{
    Lock lock = (Lock{1u}, Lock{0u});
    return v;
}

verified unsigned cond_temp(bool b, unsigned v)
    ensures (result == v)
{
    Lock lock = b ? Lock{0u} : Lock{1u};
    return v;
}

verified unsigned const_ref(unsigned v)
    ensures (result == v)
{
    const Lock& r = Lock{1u};
    return v + r.held - 1u;
}

verified unsigned nested(unsigned v)
    ensures (result == v)
{
    Lock lock = Lock{Lock{1u}.held};
    lock.held = 0u;
    return v;
}

verified unsigned copied(unsigned v)
    ensures (result == v)
{
    Lock lock = Lock{0u};
    Lock other = lock;
    other.held = 1u;
    return v;
}

verified unsigned in_init(unsigned v)
    ensures (result == v)
{
    if (Lock lock = Lock{1u}; v > 0u) {
        return v;
    }
    return v;
}

verified unsigned outer(unsigned v)
    ensures (result == v)
{
    Outer o = Outer{Lock{1u}, v};
    return v;
}

verified Lock make(unsigned v)
    ensures (result.held == v)
{
    return Lock{v};
}

verified unsigned use_make(unsigned v)
    ensures (result == v)
{
    Lock lock = make(1u);
    return v;
}
