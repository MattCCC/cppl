// A local declared without an initializer handed to a callee that assigns
// it, attacked from the accepted side (SPEC.md VERIFIED-041,
// DEFINEDBEHAVIOR-010, STORAGE-004). The counterpart of each call in
// `negative/out_parameter_adv_refused.cpp`: a callee that assigns the local
// before any other use, then again in a loop, before a loop it may break out
// of and by an assignment whose right side reads it; a local assigned by a
// call before a loop of calls, read after it; and a local initialized before
// it is handed to the callees whose `goto` passes the assignment, whose
// `switch` has no `default` or whose unsafe block reads it first. Each is
// proven with nothing unresolved, those through an unsafe block or a loop
// with no `decreases` for partial correctness only, and the program checks
// each claim against what it computes.
// `tests/e2e/out_parameter_adversarial.sh` drives it.
#include <cstdio>

unsigned observed = 0u;

verified void in_loop(unsigned& r, unsigned n)
    expects (n < 10u)
    ensures (r < 10u)
{
    r = 0u;
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n && r < 10u)
        decreases (n - i)
    {
        r = i;
        i = i + 1u;
    }
}

verified unsigned use_loop(unsigned n)
    expects (n < 10u)
    ensures (result < 10u)
{
    unsigned r;
    in_loop(r, n);
    return r;
}

verified void skipped(unsigned& r, bool c)
    ensures (c ? r == old(r) : r == 1u)
{
    if (c) {
        goto done;
    }
    r = 1u;
done:
    return;
}

verified unsigned use_skipped(bool c)
    ensures (result == (c ? 0u : 1u))
{
    unsigned r = 0u;
    skipped(r, c);
    return r;
}

verified void switched(unsigned& r, unsigned k)
    ensures (k == 0u ? r == 1u : (k == 1u ? r == 2u : r == old(r)))
{
    switch (k) {
        case 0u:
            r = 1u;
            break;
        case 1u:
            r = 2u;
            break;
    }
}

verified unsigned use_switched(unsigned k)
    ensures (result <= 2u)
{
    unsigned r = 0u;
    switched(r, k);
    return r;
}

verified void peeked(unsigned& r, unsigned x)
    ensures (r == x)
{
    unsafe {
        observed = r;
    }
    r = x;
}

verified unsigned use_peeked(unsigned x)
    ensures (result == x)
{
    unsigned r = 0u;
    peeked(r, x);
    return r;
}

verified void broke(unsigned& r, bool c)
    ensures (r <= 1u)
{
    r = 0u;
    while (true)
        invariant (r == 0u)
    {
        if (c) {
            break;
        }
        r = 1u;
        return;
    }
}

verified unsigned use_broke(bool c)
    ensures (result <= 1u)
{
    unsigned r;
    broke(r, c);
    return r;
}

verified void self_assign(unsigned& r, unsigned x)
    ensures (r == x)
{
    r = x;
    r = r * 0u + x;
}

verified unsigned use_self(unsigned x)
    ensures (result == x)
{
    unsigned r;
    self_assign(r, x);
    return r;
}

verified void set_out(unsigned& r, unsigned x)
    ensures (r == x)
{
    r = x;
}

verified unsigned use_loop_call(unsigned n)
    expects (n < 10u)
    ensures (result <= n)
{
    unsigned r;
    set_out(r, n);
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n && r <= n)
        decreases (n - i)
    {
        set_out(r, i);
        i = i + 1u;
    }
    return r;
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
        const bool c = v % 2u == 0u;
        check("use_loop", v, use_loop(v), use_loop(v) < 10u);
        check("use_skipped", v, use_skipped(c), use_skipped(c) == (c ? 0u : 1u));
        check("use_switched", v, use_switched(v), use_switched(v) <= 2u);
        check("use_peeked", v, use_peeked(v), use_peeked(v) == v && observed == 0u);
        check("use_broke", v, use_broke(c), use_broke(c) <= 1u);
        check("use_self", v, use_self(v), use_self(v) == v);
        check("use_loop_call", v, use_loop_call(v), use_loop_call(v) <= v);
    }
    std::printf("%u failures, digest %llu\n", failures, digest);
    return failures == 0u ? 0 : 1;
}
