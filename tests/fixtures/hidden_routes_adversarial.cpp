// What Clang runs that no call in an unsafe block spells, attacked from the
// accepted side (SPEC.md EXCEPT-001, CLASS-005). The counterpart of each call
// in `negative/hidden_routes_adv_calls.cpp`: each callee whose block may raise
// an exception through a conversion in a range-for loop over a `std::vector`,
// a `std::array` or a C array, a loop variable's or a structured binding's
// copy, a rewritten `!=`, a constructor's default argument, a virtual call
// through a base pointer, an array element's destructor, a base's default
// member initializer or a function template's default argument is called
// before a lock is declared, with no destructor to run as it unwinds. Each is
// proven with nothing unresolved, the callees for partial correctness only,
// and the program checks each claim against what it computes, the exceptions
// included. `tests/e2e/hidden_routes_adversarial.sh` drives it.
#include <array>
#include <cstddef>
#include <cstdio>
#include <vector>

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

struct Converts {
    unsigned x;
    operator unsigned() const {
        if (x == 1u) {
            throw 6;
        }
        return x;
    }
};

struct Cmp {
    unsigned v;
    bool operator==(const Cmp& o) const {
        if (v == 1u) {
            throw 11;
        }
        return v == o.v;
    }
};

struct Member {
    unsigned x;
    Member(unsigned v) noexcept : x(v) {}
    Member(const Member& other) : x(other.x) {
        if (other.x == 1u) {
            throw 8;
        }
    }
};

struct Defarg {
    unsigned v;
    Defarg(unsigned x, int d = thrower()) noexcept : v(x) {
        (void)d;
    }
};

struct Base {
    virtual ~Base() = default;
    virtual unsigned f(unsigned x) const noexcept(false) {
        return x;
    }
};

struct Over : Base {
    unsigned f(unsigned x) const override {
        if (x == 1u) {
            throw 10;
        }
        return x;
    }
};

struct InitBase {
    int v = thrower();
};

struct InitDerived : InitBase {
    unsigned w;
};

template <typename T> void templated(T x, int d = thrower()) noexcept {
    (void)x;
    (void)d;
}

struct Pair2 {
    Member a;
    Member b;
};

verified void vector_loop_risky(unsigned x)
    ensures (true)
{
    unsafe {
        const std::vector<Converts> items{Converts{0u}, Converts{x}};
        for (const unsigned v : items) {
            (void)v;
        }
    }
}

verified void rewritten_risky(unsigned x)
    ensures (true)
{
    unsafe {
        const Cmp a{x};
        const Cmp b{0u};
        if (a != b) {
            (void)a;
        }
    }
}

verified void ctor_default_risky(unsigned x)
    ensures (true)
{
    unsafe {
        if (x == 1u) {
            const Defarg d(x);
            (void)d;
        }
    }
}

verified void dispatched_risky(unsigned x)
    ensures (true)
{
    unsafe {
        const Over o;
        const Base* p = &o;
        (void)p->f(x);
    }
}

verified void array_destroyed_risky(unsigned x)
    ensures (true)
{
    unsafe {
        if (x == 1u) {
            Raising arr[2];
            (void)arr;
        }
    }
}

verified void base_initializer_risky(unsigned x)
    ensures (true)
{
    unsafe {
        if (x == 1u) {
            InitDerived d{};
            (void)d;
        }
    }
}

verified void template_default_risky(unsigned x)
    ensures (true)
{
    unsafe {
        if (x == 1u) {
            templated(x);
        }
    }
}

verified void std_array_loop_risky(unsigned x)
    ensures (true)
{
    unsafe {
        const std::array<Converts, 2> items{{{0u}, {x}}};
        for (const unsigned v : items) {
            (void)v;
        }
    }
}

verified void c_array_loop_risky(unsigned x)
    ensures (true)
{
    unsafe {
        const Converts items[2] = {{0u}, {x}};
        for (const unsigned v : items) {
            (void)v;
        }
    }
}

verified void loop_copy_risky(unsigned x)
    ensures (true)
{
    unsafe {
        const Member items[2] = {Member(0u), Member(x)};
        for (const Member m : items) {
            (void)m;
        }
    }
}

verified void binding_copy_risky(unsigned x)
    ensures (true)
{
    unsafe {
        const Pair2 pair{Member(0u), Member(x)};
        auto [a, b] = pair;
        (void)a;
        (void)b;
    }
}

verified unsigned vector_loop_before(unsigned v, unsigned t)
    ensures (result == v)
{
    vector_loop_risky(t);
    Lock lock{1u, 0u};
    lock.held = 0u;
    return v;
}

verified unsigned rewritten_before(unsigned v, unsigned t)
    ensures (result == v)
{
    rewritten_risky(t);
    Lock lock{1u, 0u};
    lock.held = 0u;
    return v;
}

verified unsigned ctor_default_before(unsigned v, unsigned t)
    ensures (result == v)
{
    ctor_default_risky(t);
    Lock lock{1u, 0u};
    lock.held = 0u;
    return v;
}

verified unsigned dispatched_before(unsigned v, unsigned t)
    ensures (result == v)
{
    dispatched_risky(t);
    Lock lock{1u, 0u};
    lock.held = 0u;
    return v;
}

verified unsigned array_destroyed_before(unsigned v, unsigned t)
    ensures (result == v)
{
    array_destroyed_risky(t);
    Lock lock{1u, 0u};
    lock.held = 0u;
    return v;
}

verified unsigned base_initializer_before(unsigned v, unsigned t)
    ensures (result == v)
{
    base_initializer_risky(t);
    Lock lock{1u, 0u};
    lock.held = 0u;
    return v;
}

verified unsigned template_default_before(unsigned v, unsigned t)
    ensures (result == v)
{
    template_default_risky(t);
    Lock lock{1u, 0u};
    lock.held = 0u;
    return v;
}

verified unsigned std_array_loop_before(unsigned v, unsigned t)
    ensures (result == v)
{
    std_array_loop_risky(t);
    Lock lock{1u, 0u};
    lock.held = 0u;
    return v;
}

verified unsigned c_array_loop_before(unsigned v, unsigned t)
    ensures (result == v)
{
    c_array_loop_risky(t);
    Lock lock{1u, 0u};
    lock.held = 0u;
    return v;
}

verified unsigned loop_copy_before(unsigned v, unsigned t)
    ensures (result == v)
{
    loop_copy_risky(t);
    Lock lock{1u, 0u};
    lock.held = 0u;
    return v;
}

verified unsigned binding_copy_before(unsigned v, unsigned t)
    ensures (result == v)
{
    binding_copy_risky(t);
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
        check("vector_loop_before", v, vector_loop_before(v, 0u), vector_loop_before(v, 0u) == v);
        check("rewritten_before", v, rewritten_before(v, 0u), rewritten_before(v, 0u) == v);
        check("ctor_default_before", v, ctor_default_before(v, 0u), ctor_default_before(v, 0u) == v);
        check("dispatched_before", v, dispatched_before(v, 0u), dispatched_before(v, 0u) == v);
        check("array_destroyed_before", v, array_destroyed_before(v, 0u), array_destroyed_before(v, 0u) == v);
        check("base_initializer_before", v, base_initializer_before(v, 0u), base_initializer_before(v, 0u) == v);
        check("template_default_before", v, template_default_before(v, 0u), template_default_before(v, 0u) == v);
        check("std_array_loop_before", v, std_array_loop_before(v, 0u), std_array_loop_before(v, 0u) == v);
        check("c_array_loop_before", v, c_array_loop_before(v, 0u), c_array_loop_before(v, 0u) == v);
        check("loop_copy_before", v, loop_copy_before(v, 0u), loop_copy_before(v, 0u) == v);
        check("binding_copy_before", v, binding_copy_before(v, 0u), binding_copy_before(v, 0u) == v);
        unsigned raised = 0u;
        raised += raises([v] { (void)vector_loop_before(v, 1u); });
        raised += raises([v] { (void)rewritten_before(v, 1u); });
        raised += raises([v] { (void)ctor_default_before(v, 1u); });
        raised += raises([v] { (void)dispatched_before(v, 1u); });
        raised += raises([v] { (void)base_initializer_before(v, 1u); });
        raised += raises([v] { (void)template_default_before(v, 1u); });
        raised += raises([v] { (void)std_array_loop_before(v, 1u); });
        raised += raises([v] { (void)c_array_loop_before(v, 1u); });
        raised += raises([v] { (void)loop_copy_before(v, 1u); });
        raised += raises([v] { (void)binding_copy_before(v, 1u); });
        check("raised", v, raised, raised == 10u);
    }
    std::printf("%u failures, digest %llu\n", failures, digest);
    return failures == 0u ? 0 : 1;
}
