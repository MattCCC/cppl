// SPEC: CONTRACT-016, CONTRACT-014, CLASS-018, CLASS-020, CONSTRUCT-074
#include <typeinfo>

verified unsigned mismatch(unsigned x)
    expects (x > 0u)
    invariant (x <= 8u)
    ensures (result == x);

verified unsigned mismatch(unsigned y)
    expects (y > 0u && y <= 8u)
    ensures (result == y)
{
    return y;
}

verified void undefined_exit(unsigned& n)
    expects (n != 0u)
    invariant (6u / n <= 6u)
{
    n = 0u;
}

// SPEC: CONTRACT-016. At exit k = 1 refutes the invariant even though
// the returned value is zero. Capturing k in the result slot hides it.
verified unsigned bound(unsigned& x)
    invariant (forall (unsigned k) { k <= x ==> k == 0u })
    ensures (result == 0u)
{
    x = 1u;
    return 0u;
}

verified void can_throw(unsigned& x, bool stop)
    invariant (x <= 8u)
{
    if (stop) {
        x = 9u;
        throw 1;
    }
}

// SPEC: CONTRACT-016, EXCEPT-001. A catch handler cannot import the
// normal-return invariant after the callee wrote through a reference.
verified unsigned handler()
    ensures (result <= 8u)
{
    unsigned v = 0u;
    try {
        can_throw(v, true);
    } catch (...) {
        return v;
    }
    return 0u;
}

verified void broken(unsigned& x, bool ok)
    invariant (x <= 8u)
{
    if (ok)
        return;
    x = 9u;
}

verified void preserved(unsigned& x)
    invariant (x <= 8u)
{
    x = 0u;
}

verified unsigned invalid_call()
    ensures (result == 0u)
{
    unsigned x = 9u;
    preserved(x);
    return x;
}

verified unsigned bad_branch(unsigned x, bool left)
    expects (x <= 10u)
    ensures (result <= 10u)
{
    if (left)
        return x;
    return 11u;
}

struct Meter {
    unsigned level;
    verified void raise()
        invariant (level <= 8u)
    {
        level = 9u;
    }
};

struct First {
    unsigned left;
};

struct Second {
    unsigned right;
};

struct Pair : First, Second {
    unsigned tail;
};

verified unsigned missing_grant(Pair* p)
    ensures (result == 4u)
{
    static_cast<Second*>(p)->right = 4u;
    return 4u;
}

verified unsigned stale_base(Pair* p)
    expects (readable(p) && writable(p))
    ensures (result == 4u)
{
    p->right = 4u;
    static_cast<Second*>(p)->right = 5u;
    return static_cast<const Pair*>(static_cast<const Second*>(p))->right;
}

verified unsigned unchecked_downcast(Second* p)
    expects (readable(p))
    ensures (result == 4u)
{
    return static_cast<const Pair*>(p)->tail;
}

struct Reader {
    virtual ~Reader() = default;
    virtual verified unsigned read(const unsigned* p, const unsigned* q, unsigned n, unsigned m) const
        expects (readable(p, n))
        ensures (result == 7u) = 0;
};

struct WrongPlace final : Reader {
    verified unsigned read(const unsigned* p, const unsigned* q, unsigned n, unsigned m) const override
        expects (readable(q, n))
        ensures (result == 7u)
    {
        return 7u;
    }
};

struct WrongCount final : Reader {
    verified unsigned read(const unsigned* p, const unsigned* q, unsigned n, unsigned m) const override
        expects (readable(p, m))
        ensures (result == 7u)
    {
        return 7u;
    }
};

struct Guard {
    virtual ~Guard() = default;
    virtual verified void check(unsigned& n) const
        invariant (n <= 8u) = 0;
};

struct Narrow final : Guard {
    verified void check(unsigned& n) const override
        invariant (n <= 7u)
    {
        n = 0u;
    }
};

struct OptionalReader {
    virtual ~OptionalReader() = default;
    virtual verified unsigned read(const unsigned* p) const
        expects (p == nullptr || readable(p))
        ensures (result == 7u) = 0;
};

struct Strict final : OptionalReader {
    verified unsigned read(const unsigned* p) const override
        expects (readable(p))
        ensures (result == 7u)
    {
        return 7u;
    }
};

struct Lock {
    unsigned held;
    verified explicit Lock(unsigned x)
        expects (x <= 1u)
        ensures (held == x) : held(x) {}
    verified ~Lock()
        expects (held == 0u)
    {}
};

verified unsigned checked(unsigned x)
    ensures (result == x)
{
    if (x == 0u)
        throw 1;
    return x;
}

struct BadEntry final : virtual Lock {
    verified BadEntry()
        ensures (held == 2u) : Lock(2u) {}
};

struct BadExit final : virtual Lock {
    unsigned own;
    verified explicit BadExit(unsigned x)
        ensures (held == 0u) : Lock(1u), own(checked(x)) {
        held = 0u;
    }
};

// Calling a complete destructor here would also destroy the virtual
// base. Its actual base-object invocation skips that call.
struct Active {
    unsigned state;
    verified ~Active()
        expects (state == 0u)
    {}
};

struct Intermediate : virtual Active {
    verified ~Intermediate()
        expects (state == 0u)
    {}
};

struct Last final : Intermediate {
    unsigned payload;
};

verified unsigned separate_cleanup()
    ensures (result == 0u)
{
    Last object{};
    return 0u;
}

struct Root {
    unsigned id;
};

struct Middle : virtual Root {
    verified ~Middle()
        expects (id == 0u)
    {}
};

struct Complete final : Middle {
    unsigned extra;
};

verified unsigned bad_cleanup()
    ensures (result == 4u)
{
    Complete object{};
    object.id = 1u;
    return 4u;
}

struct Shape {
    virtual ~Shape() = default;
    unsigned id;
};

struct Square final : virtual Shape {
    unsigned side;
};

verified unsigned wrong_downcast(Square square)
    ensures (result == square.id)
{
    return dynamic_cast<const Square&>(static_cast<const Shape&>(square)).side;
}

verified bool wrong_identity(Square square, Shape shape)
    ensures (result)
{
    return typeid(static_cast<const Shape&>(square)) == typeid(shape);
}

int main() {}
