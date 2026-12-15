// A local of a class with a destructor initialized from a braced functional
// cast, and one declared by a labelled statement, attacked from the accepted
// side (SPEC.md CONTRACT-012, CLASS-005, STMT-008). The true counterpart of
// each claim in `negative/destructor_casts_adv_*.cpp`: `Lock{...}` copied to
// the local by `=`, `auto`, parentheses and direct initialization, an empty
// list, a default member initializer the body resets, a member list and an
// array member of zeros, a conditional member the precondition settles, a
// loop body resetting its lock before `break`; and labelled locals reset
// before an inner return, under two labels, in a nested block, in a loop body
// and reached by a forward `goto`. Each destructor's precondition holds where
// it runs, each proven with nothing unresolved, and the program checks each
// claim against what it computes. `tests/e2e/destructor_casts_adversarial.sh`
// drives it.
#include <cstdio>

struct Lock {
    unsigned held;

    verified ~Lock()
        expects (held == 0u)
    {}
};

struct Pinned {
    unsigned held = 1u;
    unsigned spare;

    verified ~Pinned()
        expects (held == 0u)
    {}
};

struct Pair {
    unsigned a;
    unsigned b;

    verified ~Pair()
        expects (a == 0u && b == 0u)
    {}
};

struct Multi {
    unsigned held[2];

    verified ~Multi()
        expects (held[0] == 0u && held[1] == 0u)
    {}
};

verified unsigned reset_after(unsigned v)
    ensures (result == v)
{
    Lock lock = Lock{1u};
    lock.held = 0u;
    return v;
}

verified unsigned listed(unsigned v)
    ensures (result == v)
{
    Lock lock = Lock{0u};
    return v;
}

verified unsigned auto_temp(unsigned v)
    expects (v == 0u)
    ensures (result == v)
{
    auto lock = Lock{v};
    return v;
}

verified unsigned parens(unsigned v)
    ensures (result == v)
{
    Lock lock = (Lock{0u});
    return v;
}

verified unsigned direct_paren(unsigned v)
    ensures (result == v)
{
    Lock lock(Lock{0u});
    return v;
}

verified unsigned empty_list(unsigned v)
    ensures (result == v)
{
    Lock lock = Lock{};
    return v;
}

verified unsigned defaulted(unsigned v)
    ensures (result == v)
{
    Pinned pin = Pinned{};
    pin.held = 0u;
    return v;
}

verified unsigned both_zero(unsigned v)
    ensures (result == v)
{
    Pair pair = Pair{0u, 0u};
    return v;
}

verified unsigned multi_zero(unsigned v)
    ensures (result == v)
{
    Multi m = Multi{{0u, 0u}};
    return v;
}

verified unsigned chosen(unsigned v)
    expects (v <= 3u)
    ensures (result == v)
{
    Lock lock = Lock{v > 3u ? 1u : 0u};
    return v;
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
        Lock lock = Lock{i};
        if (i == 2u) {
            lock.held = 0u;
            break;
        }
        lock.held = 0u;
    }
    return i;
}

verified unsigned held_at_return(unsigned x)
    ensures (result == x)
{
ready:
    Lock lock{0u};
    lock.held = 1u;
    if (x > 0u) {
        lock.held = 0u;
        return x;
    }
    lock.held = 0u;
    return x;
}

verified unsigned stacked(unsigned x)
    ensures (result == x)
{
first:
second:
    Lock lock{0u};
    return x;
}

verified unsigned nested(unsigned x)
    ensures (result == x)
{
    {
ready:
        Lock lock{1u};
        lock.held = 0u;
    }
    return x;
}

verified unsigned looped(unsigned n)
    expects (n < 10u)
    ensures (result <= n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        i = i + 1u;
ready:
        Lock lock{1u};
        if (i == 2u) {
            lock.held = 0u;
            break;
        }
        lock.held = 0u;
    }
    return i;
}

verified unsigned cast_labelled(unsigned x)
    ensures (result == x)
{
ready:
    Lock lock = Lock{0u};
    return x;
}

verified unsigned forward_to(unsigned x)
    ensures (result == x)
{
    if (x == 0u) {
        goto ready;
    }
ready:
    Lock lock{0u};
    return x;
}

struct Outer {
    Lock inner;
    unsigned x;
};

verified unsigned outer(unsigned v)
    ensures (result == v)
{
    Outer o = Outer{Lock{0u}, v};
    return o.x;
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
    for (unsigned v = 0u; v < 10u; ++v) {
        check("reset_after", v, reset_after(v), reset_after(v) == v);
        check("listed", v, listed(v), listed(v) == v);
        check("parens", v, parens(v), parens(v) == v);
        check("direct_paren", v, direct_paren(v), direct_paren(v) == v);
        check("empty_list", v, empty_list(v), empty_list(v) == v);
        check("defaulted", v, defaulted(v), defaulted(v) == v);
        check("both_zero", v, both_zero(v), both_zero(v) == v);
        check("multi_zero", v, multi_zero(v), multi_zero(v) == v);
        if (v <= 3u) {
            check("chosen", v, chosen(v), chosen(v) == v);
        }
        check("broken", v, broken(v), broken(v) <= v);
        check("held_at_return", v, held_at_return(v), held_at_return(v) == v);
        check("stacked", v, stacked(v), stacked(v) == v);
        check("nested", v, nested(v), nested(v) == v);
        check("looped", v, looped(v), looped(v) <= v);
        check("cast_labelled", v, cast_labelled(v), cast_labelled(v) == v);
        check("outer", v, outer(v), outer(v) == v);
        check("forward_to", v, forward_to(v), forward_to(v) == v);
    }
    check("auto_temp", 0, auto_temp(0u), auto_temp(0u) == 0u);
    std::printf("%u failures, digest %llu\n", failures, digest);
    return failures == 0u ? 0 : 1;
}
