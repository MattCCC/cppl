// SPEC: CLASS-005, CLASS-015
// Braced functional casts of a class with a destructor in C++14, attacked
// (SPEC.md CLASS-005, CLASS-015). Before C++17 `Lock lock = Lock{...}` makes a
// temporary and copies or moves it into the local, and both are destroyed:
// the local's initializer is no longer the list itself. Each form is refused
// by name in C++14 -- a false claim and a true one alike, by `=`, `auto`,
// parentheses and direct initialization, an arm of a conditional and a nested
// cast -- where C++17 and later read the list
// (`destructor_casts_adversarial.cpp`).

struct Lock {
    unsigned held;

    verified ~Lock()
        expects (held == 0u)
    {}
};

verified unsigned held_one(unsigned v)
    ensures (result == v)
{
    Lock lock = Lock{1u};
    return v;
}

verified unsigned reset_after(unsigned v)
    ensures (result == v)
{
    Lock lock = Lock{1u};
    lock.held = 0u;
    return v;
}

verified unsigned listed(unsigned v)
    ensures (result == v)
{
    Lock lock = Lock{0u};
    return v;
}

verified unsigned auto_temp(unsigned v)
    ensures (result == v)
{
    auto lock = Lock{v};
    return v;
}

verified unsigned parens(unsigned v)
    ensures (result == v)
{
    Lock lock = (Lock{0u});
    return v;
}

verified unsigned direct_paren(unsigned v)
    ensures (result == v)
{
    Lock lock(Lock{0u});
    return v;
}

verified unsigned cond_temp(bool b, unsigned v)
    ensures (result == v)
{
    Lock lock = b ? Lock{0u} : Lock{1u};
    return v;
}

verified unsigned nested(unsigned v)
    ensures (result == v)
{
    Lock lock = Lock{Lock{1u}.held};
    lock.held = 0u;
    return v;
}
