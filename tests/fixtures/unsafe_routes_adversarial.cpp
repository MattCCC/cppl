// Unsafe blocks reaching a structured binding's object and raising
// exceptions by other routes, attacked from the accepted side (SPEC.md
// UNSAFE-003, UNSAFE-005, EXCEPT-001, CLASS-005). The counterpart of each
// claim in `negative/unsafe_routes_adv_*.cpp`: a block writing a binding's
// name leaves another object, and one writing a copy's name leaves the object
// copied; and each callee whose block may raise an exception through a
// function pointer, a lambda, a rethrow, a conversion or a copy is called
// before a lock is declared, with no destructor to run as it unwinds. Each is
// proven with nothing unresolved, those calling a block that need not return
// for partial correctness only, and the program checks each claim against
// what it computes. `tests/e2e/unsafe_routes_adversarial.sh` drives it.
#include <cstdio>

struct Pair {
    unsigned a;
    unsigned b;
};

struct Lock {
    unsigned held;
    unsigned spare;

    verified ~Lock()
        expects (held == 0u)
    {
        spare = 1u / (1u - held);
    }
};

void plain_thrower(unsigned x) {
    if (x == 1u) {
        throw 3;
    }
}

struct Converts {
    unsigned x;

    operator int() const {
        if (x == 1u) {
            throw 6;
        }
        return 0;
    }
};

struct Member {
    unsigned x;

    Member(unsigned v) : x(v) {}

    Member(const Member& other) : x(other.x) {
        if (other.x == 1u) {
            throw 8;
        }
    }
};

struct Holder {
    Member m;
};

verified unsigned other_kept(unsigned x)
    ensures (result == 7u)
{
    Pair pair{5u, 6u};
    Pair other{7u, 8u};
    auto& [a, b] = pair;
    unsafe {
        a = 9u;
    }
    return other.a;
}

verified unsigned copy_kept(unsigned x)
    ensures (result == 5u)
{
    Pair pair{5u, 6u};
    auto [a, b] = pair;
    unsafe {
        a = 9u;
    }
    return pair.a;
}

verified void pointer_risky(unsigned x)
    ensures (true)
{
    unsafe {
        void (*f)(unsigned) = plain_thrower;
        f(x);
    }
}

verified void lambda_risky(unsigned x)
    ensures (true)
{
    unsafe {
        auto raise = [](unsigned y) {
            if (y == 1u) {
                throw 4;
            }
        };
        raise(x);
    }
}

verified void rethrow_risky(unsigned x)
    ensures (true)
{
    unsafe {
        try {
            if (x == 1u) {
                throw 1;
            }
        } catch (...) {
            throw;
        }
    }
}

verified void convert_risky(unsigned x)
    ensures (true)
{
    unsafe {
        const Converts c{x};
        const int i = c;
        (void)i;
    }
}

verified void copy_risky(unsigned x)
    ensures (true)
{
    unsafe {
        const Holder h{Member(x)};
        const Holder copy = h;
        (void)copy;
    }
}

verified unsigned pointer_before(unsigned v, unsigned t)
    ensures (result == v)
{
    pointer_risky(t);
    Lock lock{1u, 0u};
    lock.held = 0u;
    return v;
}

verified unsigned lambda_before(unsigned v, unsigned t)
    ensures (result == v)
{
    lambda_risky(t);
    Lock lock{1u, 0u};
    lock.held = 0u;
    return v;
}

verified unsigned rethrow_before(unsigned v, unsigned t)
    ensures (result == v)
{
    rethrow_risky(t);
    Lock lock{1u, 0u};
    lock.held = 0u;
    return v;
}

verified unsigned convert_before(unsigned v, unsigned t)
    ensures (result == v)
{
    convert_risky(t);
    Lock lock{1u, 0u};
    lock.held = 0u;
    return v;
}

verified unsigned copy_before(unsigned v, unsigned t)
    ensures (result == v)
{
    copy_risky(t);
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

int main() {
    for (unsigned v = 0u; v < 4u; ++v) {
        check("other_kept", v, other_kept(v), other_kept(v) == 7u);
        check("copy_kept", v, copy_kept(v), copy_kept(v) == 5u);
        check("pointer_before", v, pointer_before(v, 0u), pointer_before(v, 0u) == v);
        check("lambda_before", v, lambda_before(v, 0u), lambda_before(v, 0u) == v);
        check("rethrow_before", v, rethrow_before(v, 0u), rethrow_before(v, 0u) == v);
        check("convert_before", v, convert_before(v, 0u), convert_before(v, 0u) == v);
        check("copy_before", v, copy_before(v, 0u), copy_before(v, 0u) == v);
        unsigned raised = 0u;
        try {
            pointer_before(v, 1u);
        } catch (...) {
            ++raised;
        }
        try {
            copy_before(v, 1u);
        } catch (...) {
            ++raised;
        }
        check("raised", v, raised, raised == 2u);
    }
    std::printf("%u failures, digest %llu\n", failures, digest);
    return failures == 0u ? 0 : 1;
}
