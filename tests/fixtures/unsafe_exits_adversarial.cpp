// Control leaving an unsafe block, attacked from the accepted side (SPEC.md
// UNSAFE-003, UNSAFE-005, C.11, CLASS-005; TRUST.md TCB-UNSAFE-002,
// TCB-UNSAFE-003, TCB-OBJ-012). The true counterpart of each false claim in
// `negative/unsafe_exits_adv_*.cpp`: a record returned from the block is
// unknown member by member, each within its own type; a destructor runs at
// every exit of a block that never names its object, handed what it held; a
// `break` or `continue` of a loop or switch inside the block stays there; a
// lambda's `return` is its own; a value read through a pointer before the
// block outlives the capability the block revokes; storage the block reaches
// by no name keeps its value; and a member function's block leaves what it
// returns alone. Each contract is proven for partial correctness only, and
// the program checks each claim against what it computes.
// `tests/e2e/unsafe_exits_adversarial.sh` drives it.
#include <cstdio>

unsigned samples = 0u;

// Alternates between 0 and 1, so each exit below is taken on some call and not
// on another.
unsafe unsigned sample() noexcept {
    ++samples;
    return samples % 2u;
}

void release(unsigned* p);

enum Plain { a, b, c };

struct Mixed {
    unsigned low : 3;
    bool flag;
    Plain kind;
};

struct Lock {
    unsigned held;

    verified ~Lock()
        expects (held == 0u)
    {}
};

// A bit-field the block returns holds only its width's values.
verified Mixed made(unsigned x)
    ensures (result.low < 8u)
{
    unsafe {
        if (sample() == 1u) {
            return Mixed{7u, true, c};
        }
    }
    return Mixed{0u, false, a};
}

// A narrow result holds only its type's values.
verified unsigned char narrow_result(unsigned x)
    ensures (result <= 255u)
{
    unsafe {
        if (sample() == 1u) {
            return 200u;
        }
    }
    return 0u;
}

// The lock is never named by the block, so each exit hands its destructor the
// value it was given.
verified unsigned returned(unsigned x)
    ensures (true)
{
    Lock lock{0u};
    unsafe {
        if (sample() == 1u) {
            return 0u;
        }
    }
    return 1u;
}

verified unsigned broken(unsigned n)
    expects (n < 10u)
    ensures (result <= n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        i = i + 1u;
        Lock lock{0u};
        unsafe {
            if (sample() == 1u) {
                break;
            }
        }
    }
    return i;
}

verified unsigned continued(unsigned n)
    expects (n < 10u)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        i = i + 1u;
        Lock lock{0u};
        unsafe {
            if (sample() == 1u) {
                continue;
            }
        }
    }
    return i;
}

verified unsigned jumped(unsigned x)
    ensures (result == 1u)
{
    unsigned r = 1u;
    {
        Lock lock{0u};
        unsafe {
            if (sample() == 1u) {
                goto done;
            }
        }
    }
done:
    return r;
}

// A `break` out of a block inside a switch leaves only the switch.
verified unsigned switch_only(unsigned n)
    expects (n < 10u)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        switch (i) {
            default:
                unsafe {
                    if (sample() == 1u) {
                        break;
                    }
                }
                break;
        }
        i = i + 1u;
    }
    return i;
}

// A `break` of a do-while and a `continue` of a for inside the block stay in
// it.
verified unsigned inner_loops(unsigned n)
    expects (n < 10u)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        i = i + 1u;
        unsafe {
            do {
                if (sample() == 1u) {
                    break;
                }
            } while (false);
            for (unsigned k = 0u; k < 2u; ++k) {
                if (sample() == 1u) {
                    continue;
                }
            }
        }
    }
    return i;
}

// A lambda's `return` is its own.
verified unsigned lambda_own(unsigned x)
    ensures (result == x)
{
    unsafe {
        auto g = [] {
            return 6u;
        };
        if (g() == 6u) {
            static_cast<void>(sample());
        }
    }
    return x;
}

// What was read through the pointer before the block outlives its capability.
verified unsigned read_first(unsigned* p)
    expects (readable(p))
    ensures (result < 10u)
{
    const unsigned v = *p % 10u;
    unsigned i = 0u;
    while (i < 1u)
        invariant (i <= 1u)
        decreases (1u - i)
    {
        i = i + 1u;
        unsafe {
            release(p);
            if (sample() == 1u) {
                break;
            }
        }
    }
    return v;
}

// The block reaches `w` through the reference, never `v`.
verified unsigned untouched(unsigned x)
    ensures (result == 5u)
{
    unsigned v = 5u;
    unsigned w = 7u;
    unsigned& r = w;
    unsafe {
        r = 9u;
    }
    return v;
}

struct Counter {
    unsigned n;

    // The block writes the object, never `x`, and leaves by its end or not at
    // all.
    verified unsigned bump(unsigned x)
        ensures (result == x)
    {
        unsafe {
            n = n + 1u;
        }
        return x;
    }
};

verified unsigned bumped(unsigned x)
    ensures (result == x)
{
    Counter counter{0u};
    const unsigned r = counter.bump(x);
    return r;
}

void release(unsigned*) {}

struct Pair {
    unsigned a;
    unsigned b;
};

// The block writes the copy a binding names, never the object it was copied
// from.
verified unsigned copied_source(unsigned x)
    ensures (result == 5u)
{
    Pair pair{5u, 6u};
    auto [a, b] = pair;
    unsafe {
        a = x;
    }
    return pair.a;
}

// The block may throw before the lock is declared, never while it is alive.
verified unsigned thrown_before(unsigned x)
    ensures (result == 5u)
{
    unsigned t = x;
    unsafe {
        if (t == 100u) {
            throw 5;
        }
    }
    Lock lock{0u};
    return 5u;
}

// A callee whose block neither throws nor calls what may is shown not to end
// by an exception, so it may run while the lock is alive and in a constructor.
verified unsigned quiet(unsigned x)
    ensures (result == x)
{
    unsigned spare = 0u;
    unsafe {
        spare = 1u;
    }
    return x;
}

verified unsigned held_quiet(unsigned x)
    ensures (result == x)
{
    Lock lock{0u};
    return quiet(x);
}

struct Quietly {
    unsigned a;

    verified Quietly(unsigned x)
        ensures (a == x)
        : a(0u)
    {
        a = quiet(x);
    }
};

verified unsigned quietly(unsigned x)
    ensures (result == x)
{
    const Quietly q(x);
    return q.a;
}

struct Calm {
    unsigned v = 1u;
};

// A default argument and a default member initializer that cannot throw leave
// the lock's scope by no exception.
verified unsigned gentle(unsigned t, unsigned d = quiet(1u))
    ensures (result == t)
{
    return t + d - d;
}

verified unsigned calm_held(unsigned v)
    ensures (result == v)
{
    Lock lock{1u};
    unsafe {
        Calm c{};
        static_cast<void>(c);
    }
    const unsigned r = gentle(v);
    lock.held = 0u;
    return r;
}

struct Twin {
    unsigned a;
    unsigned b;
};

template <typename T> struct Kept {
    T value;
};

thread_local unsigned visits = 0u;

// A `delete` of a scalar, a counted loop, a copy of a plain object, a plain
// specialization of a class template and a `thread_local` a literal
// initializes run nothing that may throw, so they leave the lock's scope by no
// exception.
verified unsigned plainly_held(unsigned v)
    ensures (result == v)
{
    Lock lock{1u};
    unsafe {
        unsigned* none = nullptr;
        delete none;
        unsigned sum = 0u;
        for (unsigned i = 0u; i < 3u; ++i) {
            sum += i;
        }
        const Twin twin{sum, 1u};
        const Twin copy = twin;
        const Kept<unsigned> kept{copy.a};
        visits += kept.value;
    }
    lock.held = 0u;
    return v;
}

// A function declared not to throw, and a destructor, leave no caller by an
// exception, whatever their blocks call: one reaching their end ends the
// program.
verified unsigned hushed(unsigned x) noexcept
    ensures (result == x)
{
    unsafe {
        release(nullptr);
    }
    return x;
}

struct Logged {
    unsigned held;

    verified ~Logged()
        expects (held == 0u)
    {
        unsafe {
            release(nullptr);
        }
    }
};

struct Hushed {
    unsigned a;

    verified Hushed(unsigned x)
        ensures (a == x)
        : a(0u)
    {
        a = hushed(x);
    }
};

verified unsigned hushedly(unsigned x)
    ensures (result == x)
{
    Logged logged{0u};
    const Hushed h(x);
    return h.a;
}

unsigned failures = 0u;
unsigned long long digest = 0u;

void check(const char* name, unsigned input, unsigned value, bool holds) {
    digest = digest * 1000003u + value;
    if (!holds) {
        std::printf("%s(%u) returned %u, against its contract\n", name, input, value);
        ++failures;
    }
}

int main() {
    for (unsigned x = 0u; x < 8u; ++x) {
        const Mixed m = made(x);
        check("made", x, m.low, m.low < 8u);
        const unsigned char narrow = narrow_result(x);
        check("narrow_result", x, narrow, narrow <= 255u);
        check("returned", x, returned(x), returned(x) <= 1u);
        const unsigned stopped = broken(x);
        check("broken", x, stopped, stopped <= x);
        check("continued", x, continued(x), continued(x) == x);
        check("jumped", x, jumped(x), jumped(x) == 1u);
        const unsigned switched = switch_only(x);
        check("switch_only", x, switched, switched == x);
        const unsigned looped = inner_loops(x);
        check("inner_loops", x, looped, looped == x);
        check("lambda_own", x, lambda_own(x), lambda_own(x) == x);
        unsigned held = x;
        const unsigned first = read_first(&held);
        check("read_first", x, first, first < 10u);
        check("untouched", x, untouched(x), untouched(x) == 5u);
        check("bumped", x, bumped(x), bumped(x) == x);
        check("copied_source", x, copied_source(x), copied_source(x) == 5u);
        check("thrown_before", x, thrown_before(x), thrown_before(x) == 5u);
        check("held_quiet", x, held_quiet(x), held_quiet(x) == x);
        check("quietly", x, quietly(x), quietly(x) == x);
        check("hushedly", x, hushedly(x), hushedly(x) == x);
        check("calm_held", x, calm_held(x), calm_held(x) == x);
        check("plainly_held", x, plainly_held(x), plainly_held(x) == x);
    }
    std::printf("%u failures, digest %llu\n", failures, digest);
    return failures == 0u ? 0 : 1;
}
