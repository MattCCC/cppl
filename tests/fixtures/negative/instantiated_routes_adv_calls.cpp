// SPEC: EXCEPT-001, CLASS-005
// Classes read as Clang instantiated them and `thread_local` variables
// initialized on their first use, in unsafe blocks read closed, attacked
// (SPEC.md EXCEPT-001, CLASS-005; TRUST.md TCB-EXCEPT-003). Callees' blocks
// use `thread_local` objects whose constructor throws, declared again
// `extern` in the block, as static members by their class's name, of a class
// template and of a base, and through a using-declaration; convert in a
// braced list through constructor and conversion function templates of a
// partial specialization and of a member class of a class template, and
// through a dependent base's conversion; value-initialize an aggregate whose
// member is a partial specialization with a default constructor template;
// and destroy objects whose destructor is `noexcept(B)` with `B` false or
// belongs to an explicit specialization. Each caller calls its callee while
// a lock whose destructor requires `held == 0` holds 1, and each call is
// refused as not shown not to end by an exception. The counterparts, each
// callee called before the lock is declared, are in
// `instantiated_routes_adversarial.cpp`.
#include <cstdio>

struct Lock {
    unsigned held;
    unsigned spare;

    verified ~Lock()
        expects (held == 0u)
    {
        spare = 1u / (1u - held);
    }
};

unsigned gate = 0u;

unsigned gated() {
    if (gate == 1u) {
        throw 1;
    }
    return 0u;
}

struct TlCtor {
    unsigned v;
    TlCtor() : v(gate) {
        if (gate == 1u) {
            throw 4;
        }
    }
};

thread_local TlCtor tl_global;

struct Statics {
    unsigned w;
    static thread_local TlCtor member_tl;
};
thread_local TlCtor Statics::member_tl;

template <typename T>
struct Target {
    unsigned v;
};
template <typename T>
struct Target<T*> {
    unsigned v;
    template <typename U>
    Target(U u) : v(static_cast<unsigned>(u)) {
        if (v == 1u) {
            throw 21;
        }
    }
};

template <typename T>
struct Outer {
    struct Inner {
        unsigned v;
        template <typename U>
        Inner(U u) : v(static_cast<unsigned>(u)) {
            if (v == 1u) {
                throw 22;
            }
        }
    };
    struct Inner2 {
        unsigned v;
        template <typename U>
        operator U() const {
            if (v == 1u) {
                throw 23;
            }
            return static_cast<U>(v);
        }
    };
};

template <typename T>
struct PC {
    unsigned v;
};
template <typename T>
struct PC<T*> {
    unsigned v;
    template <typename U>
    operator U() const {
        if (v == 1u) {
            throw 24;
        }
        return static_cast<U>(v);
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

template <typename T>
struct Dep : T {
};

template <typename T>
struct DefT {
    unsigned v;
};
template <typename T>
struct DefT<T*> {
    unsigned v;
    template <typename U = int>
    DefT() : v(gate) {
        if (gate == 1u) {
            throw 25;
        }
    }
};

struct HoldsDefT {
    DefT<int*> d;
    unsigned w;
};

template <bool B>
struct Dt {
    unsigned v;
    ~Dt() noexcept(B) {
        if (!B && v == 1u) {
            throw 26;
        }
    }
};

template <typename T>
struct TemplStatics {
    static thread_local TlCtor m;
};
template <typename T>
thread_local TlCtor TemplStatics<T>::m;

namespace ns {
thread_local TlCtor tl_ns;
}

template <typename T>
struct Box {
    unsigned v;
};
template <>
struct Box<long> {
    unsigned v;
    ~Box() noexcept(false) {
        if (v == 1u) {
            throw 27;
        }
    }
};

struct Base1 {
    static thread_local TlCtor inherited_tl;
};
thread_local TlCtor Base1::inherited_tl;
struct Derived1 : Base1 {
    unsigned w;
};

verified void block_extern_risky(unsigned x)
    ensures (true)
{
    unsafe {
        extern thread_local TlCtor tl_global;
        gate = x;
        (void)tl_global.v;
    }
}

verified void member_tl_risky(unsigned x)
    ensures (true)
{
    unsafe {
        gate = x;
        (void)Statics::member_tl.v;
    }
}

verified void template_member_tl_risky(unsigned x)
    ensures (true)
{
    unsafe {
        gate = x;
        (void)TemplStatics<int>::m.v;
    }
}

verified void using_tl_risky(unsigned x)
    ensures (true)
{
    unsafe {
        using ns::tl_ns;
        gate = x;
        (void)tl_ns.v;
    }
}

verified void derived_member_tl_risky(unsigned x)
    ensures (true)
{
    unsafe {
        gate = x;
        (void)Derived1::inherited_tl.v;
    }
}

verified void partial_ctor_risky(unsigned x)
    ensures (true)
{
    unsafe {
        const Target<int*> arr[1] = {x};
        (void)arr;
    }
}

verified void member_class_ctor_risky(unsigned x)
    ensures (true)
{
    unsafe {
        const Outer<int>::Inner arr[1] = {x};
        (void)arr;
    }
}

verified void partial_conversion_risky(unsigned x)
    ensures (true)
{
    unsafe {
        const PC<int*> pc{x};
        const unsigned arr[1] = {pc};
        (void)arr;
    }
}

verified void member_class_conversion_risky(unsigned x)
    ensures (true)
{
    unsafe {
        const Outer<int>::Inner2 in{x};
        const unsigned arr[1] = {in};
        (void)arr;
    }
}

verified void dependent_base_risky(unsigned x)
    ensures (true)
{
    unsafe {
        const Dep<Conv> d{{x}};
        const unsigned arr[1] = {d};
        (void)arr;
    }
}

verified void partial_default_ctor_risky(unsigned x)
    ensures (true)
{
    unsafe {
        gate = x;
        const HoldsDefT h{};
        (void)h;
    }
}

verified void dependent_noexcept_risky(unsigned x)
    ensures (true)
{
    unsafe {
        const Dt<false> d{x};
        (void)d;
    }
}

verified void explicit_dtor_risky(unsigned x)
    ensures (true)
{
    unsafe {
        const Box<long> b{x};
        (void)b;
    }
}

verified unsigned block_extern_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    block_extern_risky(t);
    lock.held = 0u;
    return v;
}

verified unsigned member_tl_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    member_tl_risky(t);
    lock.held = 0u;
    return v;
}

verified unsigned template_member_tl_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    template_member_tl_risky(t);
    lock.held = 0u;
    return v;
}

verified unsigned using_tl_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    using_tl_risky(t);
    lock.held = 0u;
    return v;
}

verified unsigned derived_member_tl_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    derived_member_tl_risky(t);
    lock.held = 0u;
    return v;
}

verified unsigned partial_ctor_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    partial_ctor_risky(t);
    lock.held = 0u;
    return v;
}

verified unsigned member_class_ctor_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    member_class_ctor_risky(t);
    lock.held = 0u;
    return v;
}

verified unsigned partial_conversion_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    partial_conversion_risky(t);
    lock.held = 0u;
    return v;
}

verified unsigned member_class_conversion_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    member_class_conversion_risky(t);
    lock.held = 0u;
    return v;
}

verified unsigned dependent_base_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    dependent_base_risky(t);
    lock.held = 0u;
    return v;
}

verified unsigned partial_default_ctor_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    partial_default_ctor_risky(t);
    lock.held = 0u;
    return v;
}

verified unsigned dependent_noexcept_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    dependent_noexcept_risky(t);
    lock.held = 0u;
    return v;
}

verified unsigned explicit_dtor_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    explicit_dtor_risky(t);
    lock.held = 0u;
    return v;
}
