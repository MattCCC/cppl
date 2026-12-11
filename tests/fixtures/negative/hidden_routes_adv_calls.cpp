// SPEC: EXCEPT-001, CLASS-005
// What Clang runs that no call in an unsafe block spells, attacked (SPEC.md
// EXCEPT-001, CLASS-005; TRUST.md TCB-EXCEPT-003). Callees' blocks convert
// elements in range-for loops over a `std::vector`, a `std::array` and a
// C array through an operator that throws, copy a loop variable and a
// structured binding's object through a copy constructor that throws, compare
// with `!=` rewritten to an `operator==` that throws, construct a local whose
// constructor's default argument throws, call a virtual function through a
// base pointer whose override throws, destroy an array whose element's
// destructor throws, value-initialize an aggregate whose base's default member
// initializer throws and call a function template whose default argument
// throws. Each caller calls its callee while a lock whose destructor requires
// `held == 0` holds 1, and each call is refused as not shown not to end by an
// exception. The counterparts, each callee called before the lock is
// declared, are in `hidden_routes_adversarial.cpp`.
#include <array>
#include <cstddef>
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

template <typename T>
void templated(T x, int d = thrower()) noexcept {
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

verified unsigned vector_loop_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    vector_loop_risky(t);
    lock.held = 0u;
    return v;
}

verified unsigned rewritten_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    rewritten_risky(t);
    lock.held = 0u;
    return v;
}

verified unsigned ctor_default_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    ctor_default_risky(t);
    lock.held = 0u;
    return v;
}

verified unsigned dispatched_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    dispatched_risky(t);
    lock.held = 0u;
    return v;
}

verified unsigned array_destroyed_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    array_destroyed_risky(t);
    lock.held = 0u;
    return v;
}

verified unsigned base_initializer_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    base_initializer_risky(t);
    lock.held = 0u;
    return v;
}

verified unsigned template_default_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    template_default_risky(t);
    lock.held = 0u;
    return v;
}

verified unsigned std_array_loop_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    std_array_loop_risky(t);
    lock.held = 0u;
    return v;
}

verified unsigned c_array_loop_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    c_array_loop_risky(t);
    lock.held = 0u;
    return v;
}

verified unsigned loop_copy_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    loop_copy_risky(t);
    lock.held = 0u;
    return v;
}

verified unsigned binding_copy_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    binding_copy_risky(t);
    lock.held = 0u;
    return v;
}
