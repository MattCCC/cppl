// SPEC: EXCEPT-001, CLASS-005
// What an unsafe block holds that may throw, read closed, attacked (SPEC.md
// EXCEPT-001, CLASS-005; TRUST.md TCB-EXCEPT-003). Callees' blocks `delete`
// an object whose destructor throws, value-initialize aggregates whose
// member's or base's constructor throws or whose member's constructor has a
// default argument that throws, loop over ranges whose `begin` or increment
// throws, bind a tuple-like object whose `get` throws, capture by copy an
// object whose copy throws, construct through an inheriting constructor
// whose base's default argument throws, by parentheses and by braces,
// `delete` an object through a conversion to a pointer that throws, and
// initialize an aggregate by parentheses through a conversion that throws.
// Each caller calls its callee while a lock whose destructor requires
// `held == 0` holds 1, and each call is refused as not shown not to end by an
// exception. The counterparts, each callee called before the lock is
// declared, are in `closed_routes_adversarial.cpp`.
#include <cstddef>
#include <new>
#include <tuple>
#include <type_traits>

struct Lock {
    unsigned held;
    unsigned spare;

    verified ~Lock()
        expects (held == 0u)
    {
        spare = 1u / (1u - held);
    }
};

int thrower() {
    throw 7;
}

struct Raising {
    ~Raising() noexcept(false) {
        throw 9;
    }
};

Raising* make_raising() noexcept {
    return new (std::nothrow) Raising;
}

struct Ctor {
    unsigned v;
    Ctor() {
        throw 2;
    }
};

struct HasCtor {
    Ctor c;
    unsigned w;
};

struct Derived : Ctor {
    unsigned z;
};

struct Step {
    unsigned i;
    unsigned operator*() const noexcept {
        return i;
    }
    Step& operator++() {
        throw 4;
    }
    bool operator!=(const Step& o) const noexcept {
        return i != o.i;
    }
};

struct Range {
    Step begin() const noexcept {
        return Step{0u};
    }
    Step end() const noexcept {
        return Step{2u};
    }
};

struct BeginThrows {
    Step begin() const {
        throw 13;
    }
    Step end() const noexcept {
        return Step{2u};
    }
};

struct Tup {
    unsigned a;
    template <std::size_t I>
    unsigned get() const {
        if (a == 1u) {
            throw 12;
        }
        return a;
    }
};

namespace std {
template <>
struct tuple_size<Tup> : std::integral_constant<std::size_t, 2> {};
template <std::size_t I>
struct tuple_element<I, Tup> {
    using type = unsigned;
};
} // namespace std

struct Member {
    unsigned x;
    Member(unsigned v) noexcept : x(v) {}
    Member(const Member& other) : x(other.x) {
        if (other.x == 1u) {
            throw 8;
        }
    }
};

struct Inner {
    unsigned v;
    Inner(int d = thrower()) noexcept : v(0u) {
        (void)d;
    }
};

struct Outer {
    Inner in;
    unsigned w;
};

struct DefargBase {
    unsigned v;
    DefargBase(unsigned x, int d = thrower()) noexcept : v(x) {
        (void)d;
    }
};

struct Inherits : DefargBase {
    using DefargBase::DefargBase;
};

struct PtrConv {
    unsigned v;
    operator unsigned*() const {
        if (v == 1u) {
            throw 5;
        }
        return nullptr;
    }
};

struct Conv {
    unsigned v;
    operator unsigned() const {
        if (v == 1u) {
            throw 6;
        }
        return v;
    }
};

struct Pair {
    unsigned a;
    unsigned b;
};

verified void deleted_risky(unsigned x)
    ensures (true)
{
    unsafe {
        if (x == 1u) {
            Raising* p = make_raising();
            delete p;
        }
    }
}

verified void member_ctor_risky(unsigned x)
    ensures (true)
{
    unsafe {
        if (x == 1u) {
            HasCtor h{};
            (void)h;
        }
    }
}

verified void base_ctor_risky(unsigned x)
    ensures (true)
{
    unsafe {
        if (x == 1u) {
            Derived d{};
            (void)d;
        }
    }
}

verified void range_increment_risky(unsigned x)
    ensures (true)
{
    unsafe {
        if (x == 1u) {
            const Range range;
            for (const unsigned v : range) {
                (void)v;
            }
        }
    }
}

verified void range_begin_risky(unsigned x)
    ensures (true)
{
    unsafe {
        if (x == 1u) {
            const BeginThrows range;
            for (const unsigned v : range) {
                (void)v;
            }
        }
    }
}

verified void binding_get_risky(unsigned x)
    ensures (true)
{
    unsafe {
        const Tup t{x};
        auto [p, q] = t;
        (void)p;
        (void)q;
    }
}

verified void capture_copy_risky(unsigned x)
    ensures (true)
{
    unsafe {
        const Member m(x);
        auto l = [m] { return m.x; };
        (void)l;
    }
}

verified void member_default_risky(unsigned x)
    ensures (true)
{
    unsafe {
        if (x == 1u) {
            Outer o{};
            (void)o;
        }
    }
}

verified void inherited_default_risky(unsigned x)
    ensures (true)
{
    unsafe {
        if (x == 1u) {
            const Inherits i(x);
            (void)i;
        }
    }
}

verified void inherited_braced_risky(unsigned x)
    ensures (true)
{
    unsafe {
        if (x == 1u) {
            const Inherits i{x};
            (void)i;
        }
    }
}

verified void delete_converted_risky(unsigned x)
    ensures (true)
{
    unsafe {
        const PtrConv q{x};
        delete q;
    }
}

verified void paren_aggregate_risky(unsigned x)
    ensures (true)
{
    unsafe {
        const Conv c{x};
        const Pair p(c, 0u);
        (void)p;
    }
}

verified unsigned deleted_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    deleted_risky(t);
    lock.held = 0u;
    return v;
}

verified unsigned member_ctor_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    member_ctor_risky(t);
    lock.held = 0u;
    return v;
}

verified unsigned base_ctor_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    base_ctor_risky(t);
    lock.held = 0u;
    return v;
}

verified unsigned range_increment_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    range_increment_risky(t);
    lock.held = 0u;
    return v;
}

verified unsigned range_begin_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    range_begin_risky(t);
    lock.held = 0u;
    return v;
}

verified unsigned binding_get_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    binding_get_risky(t);
    lock.held = 0u;
    return v;
}

verified unsigned capture_copy_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    capture_copy_risky(t);
    lock.held = 0u;
    return v;
}

verified unsigned member_default_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    member_default_risky(t);
    lock.held = 0u;
    return v;
}

verified unsigned inherited_default_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    inherited_default_risky(t);
    lock.held = 0u;
    return v;
}

verified unsigned inherited_braced_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    inherited_braced_risky(t);
    lock.held = 0u;
    return v;
}

verified unsigned delete_converted_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    delete_converted_risky(t);
    lock.held = 0u;
    return v;
}

verified unsigned paren_aggregate_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    paren_aggregate_risky(t);
    lock.held = 0u;
    return v;
}
