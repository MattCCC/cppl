// SPEC: CONTRACT-016, VERIFIED-009, VERIFIED-010, CONTRACT-014, CLASS-018, CLASS-020
// SPEC: CLASS-015, CONSTRUCT-074, CONSTRUCT-151, DEFINEDBEHAVIOR-017
#include <cstdio>
#include <typeinfo>

// SPEC: TEMPLATE-001, CONTRACT-016. The bound is substituted separately
// for each instantiation. Only boundary versions are constrained.
template <unsigned Limit>
verified void set_limit(unsigned& x)
    invariant (x <= Limit)
{
    x = 20u;
    x = Limit;
}

verified unsigned specialized()
    ensures (result <= 8u)
{
    unsigned x = 0u;
    set_limit<4u>(x);
    set_limit<8u>(x);
    return x;
}

// An escaping exception has no invariant obligation on the final state.
verified void exceptional(unsigned& x, bool stop)
    invariant (x <= 8u)
{
    if (stop) {
        x = 9u;
        throw 1;
    }
}

verified void preserve(unsigned& x, bool clear)
    invariant (x <= 8u)
{
    if (clear) {
        x = 0u;
        return;
    }
    x = 8u;
}

verified unsigned via_call(unsigned x, bool clear)
    expects (x <= 8u)
    ensures (result <= 8u)
{
    unsigned v = x;
    preserve(v, clear);
    return v;
}

verified unsigned choose(unsigned x, unsigned limit, bool low)
    expects (limit <= 10u)
    invariant (x <= limit)
    ensures (result <= 10u)
{
    if (low)
        return x;
    return limit;
}

// The two declarations have one normalized statement, including
// short-circuit definedness on the divisor (CONTRACT-005, CONTRACT-016).
verified unsigned normalized(unsigned n)
    expects (n != 0u)
    invariant (6u / n <= 6u)
    ensures (result == n);

verified unsigned normalized(unsigned x)
    expects (x != 0u && 6u / x <= 6u)
    ensures (result == x && 6u / x <= 6u)
{
    return x;
}

verified unsigned quantified(unsigned x)
    invariant (forall (unsigned k) { k == x ==> k <= x })
    ensures (result == x)
{
    return x;
}

struct Meter {
    unsigned level;

    verified void reset()
        invariant (level <= 8u)
    {
        level = 0u;
    }
};

namespace {
struct Reader {
    virtual ~Reader() = default;
    virtual verified unsigned read(const unsigned* p, unsigned n) const
        expects (readable(p, n) && n > 0u)
        ensures (result == 7u) = 0;
};

struct Leaf final : Reader {
    unsigned tag = 7u;

    verified unsigned read(const unsigned* q, unsigned size) const override
        expects (readable(q, size) && size > 0u)
        ensures (result == 7u)
    {
        unsigned observed = q[0u];
        return 7u;
    }
};

verified unsigned dispatched(const Reader& object, const unsigned* data, unsigned size)
    expects (readable(data, size) && size > 0u)
    ensures (result == 7u)
{
    return object.read(data, size);
}
} // namespace

struct First {
    unsigned left;
};

struct Second {
    unsigned right;
};

struct Pair : First, Second {
    unsigned tail;
};

verified unsigned pointers(Pair* p)
    expects (readable(p) && writable(p))
    ensures (result == 4u)
{
    p->left = 3u;
    static_cast<Second*>(p)->right = 4u;
    if (p->left != 3u)
        return 0u;
    return static_cast<const Pair*>(static_cast<const Second*>(p))->right;
}

struct Shape {
    virtual ~Shape() = default;
    virtual unsigned sides() const = 0;
};

struct Square final : virtual Shape {
    unsigned side;

    unsigned sides() const override {
        return 4u;
    }
};

struct Circle final : Shape {
    unsigned sides() const override {
        return 0u;
    }
    unsigned radius;
};

verified unsigned side_of(Square square)
    ensures (result == square.side)
{
    return dynamic_cast<const Square&>(static_cast<const Shape&>(square)).side;
}

verified bool different(Square square, Circle circle)
    ensures (!result)
{
    return typeid(static_cast<const Shape&>(square)) == typeid(circle);
}

verified bool identical(Square square, Square other)
    ensures (result)
{
    return typeid(static_cast<const Shape&>(square)) == typeid(other);
}

struct Lock {
    unsigned held;
    verified explicit Lock(unsigned value)
        expects (value == 0u)
        ensures (held == value)
        : held(value)
    {}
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

// Lock initializes before First and is destroyed if checked throws.
struct Whole final : First, virtual Lock {
    unsigned value;
    verified explicit Whole(unsigned x)
        ensures (held == 0u && left == 2u && value == x)
        : Lock(0u), First{2u}, value(checked(x))
    {}
};

verified unsigned scoped(unsigned x)
    ensures (result == x)
{
    Whole object{x};
    return object.value;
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

verified unsigned intermediate()
    ensures (result == 4u)
{
    Complete object{};
    object.extra = 4u;
    return object.extra;
}

int main() {
    unsigned data = 1u;
    unsigned invariant = 6u;
    // SPEC: CONTRACT-006, CONTRACT-016. This ordinary C++ call has no
    // verified entry obligation and must not acquire a runtime check.
    unsigned unchecked = 99u;
    preserve(unchecked, true);
    if (unchecked != 0u)
        return 4;
    if (specialized() != 8u)
        return 2;
    unsigned escaped = 0u;
    try {
        exceptional(escaped, true);
    } catch (int) {
        if (escaped != 9u)
            return 3;
    }
    Meter meter{8u};
    meter.reset();
    Leaf reader;
    Pair pair{{1u}, {8u}, 3u};
    Square square{};
    square.side = 9u;
    std::printf("%u %u %u %u %u %u %u %u %d %d %u %u\n", via_call(invariant, true), via_call(6u, false),
                choose(2u, 3u, true), quantified(3u), meter.level, dispatched(reader, &data, 1u), pointers(&pair),
                side_of(square), different(square, Circle{}), identical(square, square), scoped(5u), intermediate());
    try {
        scoped(0u);
    } catch (int) {
        return 0;
    }
    return 1;
}
