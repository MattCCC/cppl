// What an unsafe block runs that this implementation does not read, attacked
// (SPEC.md CLASS-005, EXCEPT-001; TRUST.md TCB-EXCEPT-003): a `delete`, a
// range-based `for`, a tuple's `get`, a lambda or its closure's copy, an
// object's construction by a constructor or constructor template its class, a
// member's or a base's declares, a class template's specialization, a
// conversion a braced list applies, a `thread_local` initialized on first use.
// None is a call the block spells; each may end it by an exception while the
// lock is alive, running the lock's destructor on a member nothing establishes.
// Each is refused by name, in the block, through a function whose block holds
// it and in a constructor's; twins: `unsafe_exits_adversarial.cpp`.
#include <cstddef>
#include <tuple>
#include <utility>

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

Raising* made() noexcept {
    return nullptr;
}

struct Built {
    unsigned v;

    Built() {
        throw 2;
    }
};

struct Holder {
    Built built;
    unsigned w;
};

struct Heir : Built {
    unsigned z;
};

struct Inner {
    unsigned v;

    Inner(int d = thrower()) noexcept : v(0u) {
        static_cast<void>(d);
    }
};

struct Outer {
    Inner inner;
    unsigned w;
};

struct Step {
    unsigned i;

    unsigned operator*() const noexcept {
        return i;
    }

    Step& operator++() {
        throw 4;
    }

    bool operator!=(const Step& other) const noexcept {
        return i != other.i;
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

struct Tuple {
    unsigned a;

    template <std::size_t I>
    unsigned get() const {
        throw 12;
    }
};

template <>
struct std::tuple_size<Tuple> : std::integral_constant<std::size_t, 2> {};

template <std::size_t I>
struct std::tuple_element<I, Tuple> {
    using type = unsigned;
};

struct Copied {
    unsigned x;

    Copied(const Copied& other) : x(other.x) {
        throw 8;
    }
};

verified unsigned deleted_held(unsigned v)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    unsafe {
        delete made();
    }
    lock.held = 0u;
    return v;
}

verified unsigned member_held(unsigned v)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    unsafe {
        const Holder holder{};
        static_cast<void>(holder);
    }
    lock.held = 0u;
    return v;
}

verified unsigned base_held(unsigned v)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    unsafe {
        const Heir heir{};
        static_cast<void>(heir);
    }
    lock.held = 0u;
    return v;
}

verified unsigned argument_held(unsigned v)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    unsafe {
        const Outer outer{};
        static_cast<void>(outer);
    }
    lock.held = 0u;
    return v;
}

verified unsigned ranged_held(unsigned v)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    unsafe {
        for (const unsigned step : Range{}) {
            static_cast<void>(step);
        }
    }
    lock.held = 0u;
    return v;
}

verified unsigned bound_held(unsigned v)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    unsafe {
        const Tuple tuple{v};
        const auto [p, q] = tuple;
        static_cast<void>(p + q);
    }
    lock.held = 0u;
    return v;
}

verified unsigned captured_held(const Copied& copied, unsigned v)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    unsafe {
        static_cast<void>([copied] { return copied.x; });
        static_cast<void>(copied);
    }
    lock.held = 0u;
    return v;
}

verified unsigned ranged(unsigned v)
    ensures (true)
{
    unsafe {
        for (const unsigned step : Range{}) {
            static_cast<void>(step);
        }
    }
    return v;
}

verified unsigned ranged_through(unsigned v)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    const unsigned r = ranged(v);
    lock.held = 0u;
    return v + r - r;
}

struct Counted {
    Lock lock;
    unsigned a;
    verified Counted(unsigned x)
        ensures (a == x) : lock{0u, 0u}, a(x)
    {
        unsafe {
            for (const unsigned step : Range{}) {
                static_cast<void>(step);
            }
        }
    }
};

struct Templated {
    unsigned v;

    template <typename T = int>
    Templated(T t = T{}) {
        static_cast<void>(t);
        throw 1;
    }
};

verified unsigned templated_held(unsigned v)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    unsafe {
        const Templated templated{};
        static_cast<void>(templated);
    }
    lock.held = 0u;
    return v;
}

struct Kept {
    unsigned x;

    Kept(unsigned v) noexcept : x(v) {}

    Kept(const Kept& other) : x(other.x) {
        throw 8;
    }
};

inline const Kept kept{1u};
inline const auto reader = [held = kept] { return held.x; };

verified unsigned closure_held(unsigned v)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    unsafe {
        const auto again = reader;
        static_cast<void>(again);
    }
    lock.held = 0u;
    return v;
}

template <typename T>
struct Boxed {
    T items[2];
};

struct Seeded {
    int v = thrower();
};

verified unsigned specialized_held(unsigned v)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    unsafe {
        const Boxed<Seeded> boxed{};
        static_cast<void>(boxed);
    }
    lock.held = 0u;
    return v;
}

template <typename T>
struct Raises {
    T t;

    ~Raises() noexcept(false) {
        throw 3;
    }
};

verified unsigned raises_held(unsigned v)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    unsafe {
        const Raises<unsigned> raises{1u};
        static_cast<void>(raises);
    }
    lock.held = 0u;
    return v;
}

struct Conv {
    unsigned x;

    operator unsigned() const {
        throw 6;
    }
};

verified unsigned converted_held(const Conv& conv, unsigned v)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    unsafe {
        const unsigned converted{conv};
        static_cast<void>(converted);
    }
    lock.held = 0u;
    return v;
}

struct Lazy {
    unsigned v;

    Lazy() noexcept(false) : v(0u) {}
};

thread_local Lazy lazy;

verified unsigned lazy_held(unsigned v)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    unsafe {
        static_cast<void>(lazy.v);
    }
    lock.held = 0u;
    return v;
}

struct Morph {
    template <typename T>
    operator T() const {
        throw 7;
    }
};

verified unsigned morphed_held(const Morph& morph, unsigned v)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    unsafe {
        const unsigned morphed{morph};
        static_cast<void>(morphed);
    }
    lock.held = 0u;
    return v;
}

struct Inheriting : Conv {};

verified unsigned inherited_held(const Inheriting& inheriting, unsigned v)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    unsafe {
        const unsigned inherited{inheriting};
        static_cast<void>(inherited);
    }
    lock.held = 0u;
    return v;
}

unsigned gated();

struct Statics {
    unsigned w;
    static thread_local Lazy member_tl;
};

thread_local Lazy Statics::member_tl;

verified unsigned member_lazy_held(const Statics& statics, unsigned v)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    unsafe {
        static_cast<void>(statics.member_tl.v);
    }
    lock.held = 0u;
    return v;
}

extern thread_local unsigned later_tl;

verified unsigned later_held(unsigned v)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    unsafe {
        static_cast<void>(later_tl);
    }
    lock.held = 0u;
    return v;
}

thread_local unsigned later_tl = gated();

extern thread_local unsigned elsewhere_tl;

verified unsigned elsewhere_held(unsigned v)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    unsafe {
        static_cast<void>(elsewhere_tl);
    }
    lock.held = 0u;
    return v;
}

template <typename T>
thread_local unsigned templated_tl = gated();

verified unsigned templated_tl_held(unsigned v)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    unsafe {
        static_cast<void>(templated_tl<int>);
    }
    lock.held = 0u;
    return v;
}

template <typename T>
thread_local unsigned chosen_tl = 0u;

template <typename T>
thread_local unsigned chosen_tl<T*> = gated();

template <>
thread_local unsigned chosen_tl<long> = gated();

verified unsigned partial_tl_held(unsigned v)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    unsafe {
        static_cast<void>(chosen_tl<int*>);
    }
    lock.held = 0u;
    return v;
}

verified unsigned explicit_tl_held(unsigned v)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    unsafe {
        static_cast<void>(chosen_tl<long>);
    }
    lock.held = 0u;
    return v;
}

using Owner = Raising*;

verified unsigned deleted_by_alias_held(unsigned v)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    unsafe {
        Owner owner = made();
        delete owner;
    }
    lock.held = 0u;
    return v;
}
