// What an unsafe block holds that may throw, read closed, attacked from the
// accepted side (SPEC.md EXCEPT-001, CLASS-005). The counterpart of each call
// in `negative/closed_routes_adv_calls.cpp`: each callee whose block may raise
// an exception through a `delete`, an aggregate's member's or base's
// constructor or a member constructor's default argument, a range's `begin`
// or increment, a tuple-like binding's `get`, a lambda's capture copy, an
// inheriting constructor's default argument, a conversion to a pointer a
// `delete` makes or a conversion an aggregate initialized by parentheses
// makes is called before a lock is declared, with no destructor to run as it
// unwinds. Each is proven with nothing unresolved, the callees and their
// callers for partial correctness only, and the program checks each claim
// against what it computes, the exceptions included.
// `tests/e2e/closed_routes_adversarial.sh` drives it.
#include <cstddef>
#include <cstdio>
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
    template <std::size_t I> unsigned get() const {
        if (a == 1u) {
            throw 12;
        }
        return a;
    }
};

namespace std {
template <> struct tuple_size<Tup> : std::integral_constant<std::size_t, 2> {};
template <std::size_t I> struct tuple_element<I, Tup> {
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
        auto l = [m] {
            return m.x;
        };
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

verified unsigned deleted_before(unsigned v, unsigned t)
    ensures (result == v)
{
    deleted_risky(t);
    Lock lock{1u, 0u};
    lock.held = 0u;
    return v;
}

verified unsigned member_ctor_before(unsigned v, unsigned t)
    ensures (result == v)
{
    member_ctor_risky(t);
    Lock lock{1u, 0u};
    lock.held = 0u;
    return v;
}

verified unsigned base_ctor_before(unsigned v, unsigned t)
    ensures (result == v)
{
    base_ctor_risky(t);
    Lock lock{1u, 0u};
    lock.held = 0u;
    return v;
}

verified unsigned range_increment_before(unsigned v, unsigned t)
    ensures (result == v)
{
    range_increment_risky(t);
    Lock lock{1u, 0u};
    lock.held = 0u;
    return v;
}

verified unsigned range_begin_before(unsigned v, unsigned t)
    ensures (result == v)
{
    range_begin_risky(t);
    Lock lock{1u, 0u};
    lock.held = 0u;
    return v;
}

verified unsigned binding_get_before(unsigned v, unsigned t)
    ensures (result == v)
{
    binding_get_risky(t);
    Lock lock{1u, 0u};
    lock.held = 0u;
    return v;
}

verified unsigned capture_copy_before(unsigned v, unsigned t)
    ensures (result == v)
{
    capture_copy_risky(t);
    Lock lock{1u, 0u};
    lock.held = 0u;
    return v;
}

verified unsigned member_default_before(unsigned v, unsigned t)
    ensures (result == v)
{
    member_default_risky(t);
    Lock lock{1u, 0u};
    lock.held = 0u;
    return v;
}

verified unsigned inherited_default_before(unsigned v, unsigned t)
    ensures (result == v)
{
    inherited_default_risky(t);
    Lock lock{1u, 0u};
    lock.held = 0u;
    return v;
}

verified unsigned inherited_braced_before(unsigned v, unsigned t)
    ensures (result == v)
{
    inherited_braced_risky(t);
    Lock lock{1u, 0u};
    lock.held = 0u;
    return v;
}

verified unsigned delete_converted_before(unsigned v, unsigned t)
    ensures (result == v)
{
    delete_converted_risky(t);
    Lock lock{1u, 0u};
    lock.held = 0u;
    return v;
}

verified unsigned paren_aggregate_before(unsigned v, unsigned t)
    ensures (result == v)
{
    paren_aggregate_risky(t);
    Lock lock{1u, 0u};
    lock.held = 0u;
    return v;
}

unsigned failures = 0u;
unsigned long long digest = 0u;

void check(const char* name, long long input, long long value, bool holds) {
    digest = digest * 1000003u + static_cast<unsigned long long>(value);
    if (!holds) {
        std::printf("%s(%lld) returned %lld, against its contract\n", name, input, value);
        ++failures;
    }
}

template <typename F> unsigned raises(F call) {
    try {
        call();
    } catch (...) {
        return 1u;
    }
    return 0u;
}

int main() {
    for (unsigned v = 0u; v < 4u; ++v) {
        check("deleted_before", v, deleted_before(v, 0u), deleted_before(v, 0u) == v);
        check("member_ctor_before", v, member_ctor_before(v, 0u), member_ctor_before(v, 0u) == v);
        check("base_ctor_before", v, base_ctor_before(v, 0u), base_ctor_before(v, 0u) == v);
        check("range_increment_before", v, range_increment_before(v, 0u), range_increment_before(v, 0u) == v);
        check("range_begin_before", v, range_begin_before(v, 0u), range_begin_before(v, 0u) == v);
        check("binding_get_before", v, binding_get_before(v, 0u), binding_get_before(v, 0u) == v);
        check("capture_copy_before", v, capture_copy_before(v, 0u), capture_copy_before(v, 0u) == v);
        check("member_default_before", v, member_default_before(v, 0u), member_default_before(v, 0u) == v);
        check("inherited_default_before", v, inherited_default_before(v, 0u), inherited_default_before(v, 0u) == v);
        check("inherited_braced_before", v, inherited_braced_before(v, 0u), inherited_braced_before(v, 0u) == v);
        check("delete_converted_before", v, delete_converted_before(v, 0u), delete_converted_before(v, 0u) == v);
        check("paren_aggregate_before", v, paren_aggregate_before(v, 0u), paren_aggregate_before(v, 0u) == v);
        unsigned raised = 0u;
        raised += raises([v] { (void)deleted_before(v, 1u); });
        raised += raises([v] { (void)member_ctor_before(v, 1u); });
        raised += raises([v] { (void)base_ctor_before(v, 1u); });
        raised += raises([v] { (void)range_increment_before(v, 1u); });
        raised += raises([v] { (void)range_begin_before(v, 1u); });
        raised += raises([v] { (void)binding_get_before(v, 1u); });
        raised += raises([v] { (void)capture_copy_before(v, 1u); });
        raised += raises([v] { (void)member_default_before(v, 1u); });
        raised += raises([v] { (void)inherited_default_before(v, 1u); });
        raised += raises([v] { (void)inherited_braced_before(v, 1u); });
        raised += raises([v] { (void)delete_converted_before(v, 1u); });
        raised += raises([v] { (void)paren_aggregate_before(v, 1u); });
        check("raised", v, raised, raised == 12u);
    }
    std::printf("%u failures, digest %llu\n", failures, digest);
    return failures == 0u ? 0 : 1;
}
