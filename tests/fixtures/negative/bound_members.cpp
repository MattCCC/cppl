// SPEC: CLASS-044, CLASS-020, EXCEPT-001
// What a class holding references does not get to say. The destructor of a
// guard writes the variable it was bound to wherever the local's lifetime
// ends, so a claim that the variable keeps its value there, that the
// destructors run in another order or another number of times, that a
// precondition of the destructor is not owed, or that an object which may be
// the variable is left alone is refused by proof. A class that holds a
// reference beside a value, a reference to what is no integer, a constructor
// that does anything with the parameter but bind it, a member function that
// names the member, and a local that is not a block's own outside every loop
// are refused by name.
type Small = unsigned where (self < 4u);

struct Reset {
    unsigned& place;

    verified explicit Reset(unsigned& p)
        ensures (true)
        : place(p)
    {}

    verified ~Reset()
        ensures (place == 0u)
    {
        place = 0u;
    }
};

struct Raise {
    unsigned& place;

    verified explicit Raise(unsigned& p)
        ensures (true)
        : place(p)
    {}

    verified ~Raise()
        expects (place < 50u)
        ensures (place == old(place) + 2u)
    {
        place = place + 2u;
    }
};

struct Both {
    unsigned& first;
    unsigned& second;

    verified Both(unsigned& a, unsigned& b)
        ensures (true)
        : first(a), second(b)
    {}

    verified ~Both()
        ensures (second == 2u)
    {
        first = 1u;
        second = 2u;
    }
};

// The two members may be one object, so the first holds what the second was
// given.
struct Apart {
    unsigned& first;
    unsigned& second;

    verified Apart(unsigned& a, unsigned& b)
        ensures (true)
        : first(a), second(b)
    {}

    verified ~Apart()
        ensures (first == 1u)
    {
        first = 1u;
        second = 2u;
    }
};

struct Mixed {
    unsigned count;
    unsigned& place;

    verified explicit Mixed(unsigned& p)
        ensures (count == 0u)
        : count(0u), place(p)
    {}
};

struct Constant {
    const unsigned& place;

    verified explicit Constant(const unsigned& p)
        ensures (true)
        : place(p)
    {}
};

struct Wide {
    double& place;

    verified explicit Wide(double& p)
        ensures (true)
        : place(p)
    {}
};

struct Bounded {
    Small& place;

    verified explicit Bounded(Small& p)
        ensures (true)
        : place(p)
    {}
};

struct Writes {
    unsigned& place;

    verified explicit Writes(unsigned& p)
        ensures (true)
        : place(p)
    {
        p = 3u;
    }
};

struct Through {
    unsigned& place;

    verified explicit Through(unsigned& p)
        ensures (true)
        : place(p)
    {
        place = 3u;
    }
};

struct Dangling {
    unsigned& place;

    verified explicit Dangling(unsigned p)
        ensures (true)
        : place(p)
    {}
};

unsigned shared = 0u;

struct Global {
    unsigned& place;

    verified Global()
        ensures (true)
        : place(shared)
    {}
};

struct Delegates {
    unsigned& place;

    verified explicit Delegates(unsigned& p)
        ensures (true)
        : place(p)
    {}

    verified Delegates(unsigned& p, bool)
        ensures (true)
        : Delegates(p)
    {}
};

struct Copies {
    unsigned& place;

    verified explicit Copies(unsigned& p)
        ensures (true)
        : place(p)
    {}

    verified Copies(const Copies& other)
        ensures (true)
        : place(other.place)
    {}
};

struct States {
    unsigned& place;

    verified explicit States(unsigned& p)
        ensures (place == p)
        : place(p)
    {}
};

struct Named {
    unsigned& place;

    verified explicit Named(unsigned& p)
        ensures (true)
        : place(p)
    {}

    verified void set() const
        ensures (true)
    {
        place = 4u;
    }

    verified unsigned get() const
        ensures (result == place)
    {
        return place;
    }
};

template <class T> struct Guard {
    T& place;

    verified explicit Guard(T& p)
        ensures (true)
        : place(p)
    {}

    verified ~Guard()
        ensures (place == 0u)
    {
        place = 0u;
    }
};

struct Pair {
    unsigned left;
    unsigned right;
};

verified void may_throw(unsigned n)
    ensures (n <= 3u)
{
    if (n > 3u) {
        throw 1;
    }
}

verified void use(const Reset& guard)
    ensures (true)
{}

verified unsigned not_run()
    ensures (result == 1u)
{
    unsigned x = 1u;
    try {
        const Reset guard(x);
        throw 5;
    } catch (...) {
    }
    return x;
}

verified unsigned kept_at_block_end()
    ensures (result == 7u)
{
    unsigned x = 1u;
    {
        const Reset guard(x);
        x = 7u;
    }
    return x;
}

verified unsigned order_wrong()
    ensures (result == 0u)
{
    unsigned x = 1u;
    {
        const Raise outer(x);
        const Reset inner(x);
    }
    return x;
}

verified unsigned once_only()
    ensures (result == 3u)
{
    unsigned x = 1u;
    {
        const Raise one(x);
        const Raise two(x);
    }
    return x;
}

verified unsigned precondition_owed(unsigned n)
    ensures (true)
{
    unsigned x = n;
    {
        const Raise guard(x);
    }
    return x;
}

verified void alias_kept(unsigned& out, unsigned& other)
    ensures (other == 5u)
{
    const Reset guard(out);
    other = 5u;
}

verified void early_kept(unsigned& out, bool leave)
    ensures (out == 4u)
{
    const Reset guard(out);
    if (leave) {
        out = 4u;
        return;
    }
    out = 4u;
}

verified unsigned throwing_call_kept(unsigned n)
    ensures (result == 9u)
{
    unsigned x = 1u;
    try {
        const Reset guard(x);
        may_throw(n);
        x = 9u;
    } catch (...) {
        x = 9u;
    }
    return x;
}

verified unsigned other_member_kept()
    ensures (result == 5u)
{
    unsigned x = 5u;
    unsigned y = 6u;
    {
        const Both guard(x, y);
    }
    return x;
}

verified unsigned other_member_stated()
    ensures (result == 1u)
{
    unsigned x = 5u;
    unsigned y = 6u;
    {
        const Both guard(x, y);
    }
    return x;
}

verified unsigned member_write_forgotten()
    ensures (result == 1u)
{
    unsigned x = 1u;
    const Reset guard(x);
    guard.place = 3u;
    return x;
}

verified unsigned branch_kept(bool on)
    ensures (result == 1u)
{
    unsigned x = 1u;
    if (on) {
        const Reset guard(x);
    }
    return x;
}

verified unsigned by_value_kept(unsigned n)
    ensures (result == n)
{
    {
        const Reset guard(n);
    }
    return n;
}

verified unsigned in_loop(unsigned n)
    ensures (true)
{
    unsigned x = 1u;
    for (unsigned i = 0u; i < n; ++i) {
        const Reset guard(x);
    }
    return x;
}

verified unsigned one_for_two()
    ensures (true)
{
    unsigned x = 9u;
    {
        const Both guard(x, x);
    }
    return x;
}

verified unsigned element()
    ensures (true)
{
    unsigned values[2] = {1u, 2u};
    const Reset guard(values[0]);
    return values[1];
}

verified unsigned field()
    ensures (true)
{
    Pair pair{1u, 2u};
    const Reset guard(pair.left);
    return pair.right;
}

verified unsigned refined()
    ensures (true)
{
    Small x = 1u;
    const Reset guard(x);
    return 0u;
}

verified unsigned temporary()
    ensures (true)
{
    unsigned x = 1u;
    Reset{x};
    return x;
}

verified unsigned extended()
    ensures (true)
{
    unsigned x = 1u;
    const Reset& guard = Reset(x);
    return x;
}

verified unsigned copied()
    ensures (true)
{
    unsigned x = 1u;
    const Reset guard(x);
    const Reset other(guard);
    return x;
}

verified unsigned handed()
    ensures (true)
{
    unsigned x = 1u;
    const Reset guard(x);
    use(guard);
    return x;
}

verified unsigned in_lambda()
    ensures (true)
{
    unsigned x = 1u;
    const auto run = [&x]() {
        const Reset guard(x);
    };
    run();
    return x;
}

verified Reset made(unsigned& x)
    ensures (true)
{
    return Reset(x);
}

verified unsigned of_template()
    ensures (true)
{
    unsigned x = 1u;
    {
        const Guard<unsigned> guard(x);
    }
    return x;
}

verified unsigned of_mixed()
    ensures (true)
{
    unsigned x = 1u;
    const Mixed guard(x);
    return x;
}

verified unsigned of_writes()
    ensures (true)
{
    unsigned x = 1u;
    const Writes guard(x);
    return x;
}

verified unsigned of_global()
    ensures (true)
{
    const Global guard;
    return 0u;
}
