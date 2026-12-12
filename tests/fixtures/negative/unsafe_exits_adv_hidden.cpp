// What may throw that no expression of an unsafe block spells as a call,
// attacked (SPEC.md CLASS-005, EXCEPT-001; TRUST.md TCB-OBJ-012,
// TCB-EXCEPT-003). A `dynamic_cast` to a reference, a `typeid`, a default
// argument, a default member initializer, the destruction of a temporary whose
// destructor may throw, the initialization of an object of a class that
// declares a constructor or a destructor, and an override a virtual call may
// run, one whose callee another unit defines included: each may end the block
// by an exception while the lock is alive, which would run its destructor
// handed a member nothing establishes, and so may a default argument of a call
// outside any block, whatever its callee declares (Annex K.2). The accepted
// counterparts are in `unsafe_exits_adversarial.cpp`.
#include <typeinfo>

struct Lock {
    unsigned held;
    unsigned spare;

    verified ~Lock()
        expects (held == 0u)
    {
        spare = 1u / (1u - held);
    }
};

struct Base {
    virtual ~Base() = default;
};

struct Derived : Base {};

int thrower() {
    throw 7;
}

void defaulted(int x = thrower()) noexcept {
    static_cast<void>(x);
}

struct Defaulted {
    int v = thrower();
};

struct Raising {
    ~Raising() noexcept(false) {
        throw 9;
    }
};

Raising raised() noexcept {
    return Raising{};
}

verified unsigned elsewhere(unsigned x)
    ensures (result >= 3u);

namespace {

struct Shape {
    virtual ~Shape() = default;

    virtual verified unsigned sides(unsigned x) const
        ensures (result >= 3u)
    {
        return 3u;
    }
};

struct Thrower final : Shape {
    verified unsigned sides(unsigned x) const override
        ensures (result >= 3u)
    {
        return elsewhere(x);
    }
};

} // namespace

verified unsigned cast_held(Base& b, unsigned v)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    unsafe {
        static_cast<void>(dynamic_cast<Derived&>(b));
    }
    lock.held = 0u;
    return v;
}

verified unsigned typeid_held(unsigned v)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    unsafe {
        Base* p = nullptr;
        static_cast<void>(typeid(*p));
    }
    lock.held = 0u;
    return v;
}

verified unsigned defaulted_held(unsigned v)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    unsafe {
        defaulted();
    }
    lock.held = 0u;
    return v;
}

verified unsigned initialized_held(unsigned v)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    unsafe {
        Defaulted d{};
        static_cast<void>(d);
    }
    lock.held = 0u;
    return v;
}

verified unsigned temporary_held(unsigned v)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    unsafe {
        raised();
    }
    lock.held = 0u;
    return v;
}

verified unsigned local_held(unsigned v)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    unsafe {
        Raising r;
        static_cast<void>(r);
    }
    lock.held = 0u;
    return v;
}

verified unsigned dispatched_held(const Shape& s, unsigned v)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    unsafe {
        static_cast<void>(s.sides(1u));
    }
    lock.held = 0u;
    return v;
}

verified unsigned may_throw_value(unsigned x)
    ensures (true)
{
    unsafe {
        if (x == 1u) {
            throw 9;
        }
    }
    return 0u;
}

verified unsigned take(unsigned t, unsigned d = may_throw_value(1u)) noexcept
    ensures (result == t)
{
    return t + d - d;
}

verified unsigned argued_held(unsigned v)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    const unsigned r = take(v);
    lock.held = 0u;
    return r;
}
