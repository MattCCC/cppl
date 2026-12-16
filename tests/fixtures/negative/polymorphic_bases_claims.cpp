// SPEC: CLASS-005, CLASS-015, CLASS-016, CLASS-017, CLASS-020, CONTRACT-014
// What no polymorphic class may claim: a call that may reach a pure virtual
// function while an object of an abstract class is constructed or destroyed, a
// destructor that requires more than the one it overrides, directly or past a
// destructor C++ generates, one nothing verifies, one C++ generates that runs
// another beside it, and a destruction whose precondition is not met.
struct Named {
    unsigned tag;

    virtual verified unsigned sides() const
        ensures (result >= 3u) = 0;

    verified unsigned label() const
        ensures (result == tag)
    {
        return tag;
    }

    verified explicit Named(unsigned named)
        ensures (tag == named)
        : tag(named)
    {
        tag = label();
    }
};

struct Closing {
    unsigned tag;

    virtual verified unsigned sides() const
        ensures (result >= 3u) = 0;

    verified virtual ~Closing()
        ensures (true)
    {
        tag = sides();
    }
};

struct Handing {
    unsigned tag;

    virtual verified unsigned sides() const
        ensures (result >= 3u) = 0;

    verified explicit Handing(unsigned named)
        ensures (true);
};

verified unsigned reading(const Handing& object)
    ensures (result == object.tag)
{
    return object.tag;
}

Handing::Handing(unsigned named) : tag(named) {
    tag = reading(*this);
}

struct Lock {
    unsigned held;

    verified ~Lock()
        expects (held == 0u)
    {}
};

struct Keeper {
    unsigned count;

    verified virtual ~Keeper()
        expects (count < 10u)
    {}
};

struct Strict : Keeper {
    verified ~Strict() override
        expects (count == 0u)
    {}
};

struct Middle : Keeper {};

struct Last : Middle {
    verified ~Last() override
        expects (count == 1u)
    {}
};

struct Loose : Keeper {
    ~Loose() override {}
};

struct Wide : Keeper {
    Lock lock;
};

struct Sound final : Keeper {
    unsigned extra;

    verified explicit Sound(unsigned start)
        ensures (count == start && extra == 0u)
        : extra(0u)
    {
        count = start;
    }

    verified ~Sound() override
        expects (count < 10u)
    {}
};

verified unsigned left(unsigned value)
    ensures (result == value)
{
    Sound sound(value);
    return sound.count;
}

int main() {
    return 0;
}
