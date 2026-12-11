// Classes read as Clang instantiated them and `thread_local` variables
// initialized on their first use, in unsafe blocks read closed, attacked from
// the accepted side (SPEC.md EXCEPT-001, CLASS-005). The counterpart of each
// call in `negative/instantiated_routes_adv_calls.cpp`: each callee whose
// block may raise an exception through a `thread_local`'s first use, a
// conversion in a braced list by a template of a partial specialization, of
// a member class or of a dependent base, a partial specialization's default
// constructor template or a destructor a template argument or an explicit
// specialization lets throw is called before a lock is declared, with no
// destructor to run as it unwinds. Each is proven with nothing unresolved,
// the callees and their callers for partial correctness only, and the
// program checks each claim against what it computes, the exceptions
// included: the `thread_local` objects are first used where their
// initialization raises, which it does at least once, before any other use.
// `tests/e2e/instantiated_routes_adversarial.sh` drives it.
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

template <typename T> struct Target {
    unsigned v;
};
template <typename T> struct Target<T*> {
    unsigned v;
    template <typename U> Target(U u) : v(static_cast<unsigned>(u)) {
        if (v == 1u) {
            throw 21;
        }
    }
};

template <typename T> struct Outer {
    struct Inner {
        unsigned v;
        template <typename U> Inner(U u) : v(static_cast<unsigned>(u)) {
            if (v == 1u) {
                throw 22;
            }
        }
    };
    struct Inner2 {
        unsigned v;
        template <typename U> operator U() const {
            if (v == 1u) {
                throw 23;
            }
            return static_cast<U>(v);
        }
    };
};

template <typename T> struct PC {
    unsigned v;
};
template <typename T> struct PC<T*> {
    unsigned v;
    template <typename U> operator U() const {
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

template <typename T> struct Dep : T {};

template <typename T> struct DefT {
    unsigned v;
};
template <typename T> struct DefT<T*> {
    unsigned v;
    template <typename U = int> DefT() : v(gate) {
        if (gate == 1u) {
            throw 25;
        }
    }
};

struct HoldsDefT {
    DefT<int*> d;
    unsigned w;
};

template <bool B> struct Dt {
    unsigned v;
    ~Dt() noexcept(B) {
        if (!B && v == 1u) {
            throw 26;
        }
    }
};

template <typename T> struct TemplStatics {
    static thread_local TlCtor m;
};
template <typename T> thread_local TlCtor TemplStatics<T>::m;

namespace ns {
thread_local TlCtor tl_ns;
}

template <typename T> struct Box {
    unsigned v;
};
template <> struct Box<long> {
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

verified unsigned block_extern_before(unsigned v, unsigned t)
    ensures (result == v)
{
    block_extern_risky(t);
    Lock lock{1u, 0u};
    lock.held = 0u;
    return v;
}

verified unsigned member_tl_before(unsigned v, unsigned t)
    ensures (result == v)
{
    member_tl_risky(t);
    Lock lock{1u, 0u};
    lock.held = 0u;
    return v;
}

verified unsigned template_member_tl_before(unsigned v, unsigned t)
    ensures (result == v)
{
    template_member_tl_risky(t);
    Lock lock{1u, 0u};
    lock.held = 0u;
    return v;
}

verified unsigned using_tl_before(unsigned v, unsigned t)
    ensures (result == v)
{
    using_tl_risky(t);
    Lock lock{1u, 0u};
    lock.held = 0u;
    return v;
}

verified unsigned derived_member_tl_before(unsigned v, unsigned t)
    ensures (result == v)
{
    derived_member_tl_risky(t);
    Lock lock{1u, 0u};
    lock.held = 0u;
    return v;
}

verified unsigned partial_ctor_before(unsigned v, unsigned t)
    ensures (result == v)
{
    partial_ctor_risky(t);
    Lock lock{1u, 0u};
    lock.held = 0u;
    return v;
}

verified unsigned member_class_ctor_before(unsigned v, unsigned t)
    ensures (result == v)
{
    member_class_ctor_risky(t);
    Lock lock{1u, 0u};
    lock.held = 0u;
    return v;
}

verified unsigned partial_conversion_before(unsigned v, unsigned t)
    ensures (result == v)
{
    partial_conversion_risky(t);
    Lock lock{1u, 0u};
    lock.held = 0u;
    return v;
}

verified unsigned member_class_conversion_before(unsigned v, unsigned t)
    ensures (result == v)
{
    member_class_conversion_risky(t);
    Lock lock{1u, 0u};
    lock.held = 0u;
    return v;
}

verified unsigned dependent_base_before(unsigned v, unsigned t)
    ensures (result == v)
{
    dependent_base_risky(t);
    Lock lock{1u, 0u};
    lock.held = 0u;
    return v;
}

verified unsigned partial_default_ctor_before(unsigned v, unsigned t)
    ensures (result == v)
{
    partial_default_ctor_risky(t);
    Lock lock{1u, 0u};
    lock.held = 0u;
    return v;
}

verified unsigned dependent_noexcept_before(unsigned v, unsigned t)
    ensures (result == v)
{
    dependent_noexcept_risky(t);
    Lock lock{1u, 0u};
    lock.held = 0u;
    return v;
}

verified unsigned explicit_dtor_before(unsigned v, unsigned t)
    ensures (result == v)
{
    explicit_dtor_risky(t);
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
    unsigned first = 0u;
    first += raises([] { (void)block_extern_before(0u, 1u); });
    first += raises([] { (void)member_tl_before(0u, 1u); });
    first += raises([] { (void)template_member_tl_before(0u, 1u); });
    first += raises([] { (void)using_tl_before(0u, 1u); });
    first += raises([] { (void)derived_member_tl_before(0u, 1u); });
    check("first", 0, first > 0u ? 1 : 0, first > 0u);
    for (unsigned v = 0u; v < 4u; ++v) {
        check("block_extern_before", v, block_extern_before(v, 0u), block_extern_before(v, 0u) == v);
        check("member_tl_before", v, member_tl_before(v, 0u), member_tl_before(v, 0u) == v);
        check("template_member_tl_before", v, template_member_tl_before(v, 0u), template_member_tl_before(v, 0u) == v);
        check("using_tl_before", v, using_tl_before(v, 0u), using_tl_before(v, 0u) == v);
        check("derived_member_tl_before", v, derived_member_tl_before(v, 0u), derived_member_tl_before(v, 0u) == v);
        check("partial_ctor_before", v, partial_ctor_before(v, 0u), partial_ctor_before(v, 0u) == v);
        check("member_class_ctor_before", v, member_class_ctor_before(v, 0u), member_class_ctor_before(v, 0u) == v);
        check("partial_conversion_before", v, partial_conversion_before(v, 0u), partial_conversion_before(v, 0u) == v);
        check("member_class_conversion_before", v, member_class_conversion_before(v, 0u),
              member_class_conversion_before(v, 0u) == v);
        check("dependent_base_before", v, dependent_base_before(v, 0u), dependent_base_before(v, 0u) == v);
        check("partial_default_ctor_before", v, partial_default_ctor_before(v, 0u),
              partial_default_ctor_before(v, 0u) == v);
        check("dependent_noexcept_before", v, dependent_noexcept_before(v, 0u), dependent_noexcept_before(v, 0u) == v);
        check("explicit_dtor_before", v, explicit_dtor_before(v, 0u), explicit_dtor_before(v, 0u) == v);
        unsigned raised = 0u;
        raised += raises([v] { (void)partial_ctor_before(v, 1u); });
        raised += raises([v] { (void)member_class_ctor_before(v, 1u); });
        raised += raises([v] { (void)partial_conversion_before(v, 1u); });
        raised += raises([v] { (void)member_class_conversion_before(v, 1u); });
        raised += raises([v] { (void)dependent_base_before(v, 1u); });
        raised += raises([v] { (void)partial_default_ctor_before(v, 1u); });
        raised += raises([v] { (void)dependent_noexcept_before(v, 1u); });
        raised += raises([v] { (void)explicit_dtor_before(v, 1u); });
        check("raised", v, raised, raised == 8u);
    }
    std::printf("%u failures, digest %llu\n", failures, digest);
    return failures == 0u ? 0 : 1;
}
