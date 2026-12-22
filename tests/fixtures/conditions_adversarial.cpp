// Conditions that call `bool` functions, a `bool` used as an integer, and
// structured bindings to bit-fields, attacked from the accepted side (SPEC.md
// EXPR-007, EXPR-015, ARITH-006, CONSTRUCT-112). The true and defined
// counterpart of each claim in `negative/conditions_adv_*.cpp`: a `bool`
// parameter selecting an arm, a `bool` call's result kept across a later
// write, summed, compared with 1, compared with another call's, nested in its
// own argument, switched on, used as a subtrahend and as a factor, a
// precondition owed only where `&&` reaches the call, loops whose condition is
// a call (the argument's increment included), and names bound to bit-fields
// read after a write to the object, stored within their widths and incremented
// within their types. Each is proven with nothing unresolved, and the program
// checks each claim against what it computes.
// `tests/e2e/conditions_adversarial.sh` drives it.
#include <cstdio>

verified bool positive(unsigned x)
    ensures (result == (x > 0u))
{
    return x > 0u;
}

verified bool small(unsigned x)
    expects (x < 10u)
    ensures (result == (x < 5u))
{
    return x < 5u;
}

verified bool below(unsigned x, unsigned n)
    ensures (result <==> (x < n))
{
    return x < n;
}

verified unsigned selected(bool b, unsigned x, unsigned y)
    ensures ((b && result == x) || (!b && result == y))
{
    return b ? x : y;
}

verified unsigned stale(unsigned x)
    ensures (result <= 1u)
{
    const bool p = positive(x);
    x = 0u;
    if (p) {
        return x;
    }
    return 1u;
}

verified unsigned summed(unsigned x, unsigned y)
    ensures (result <= 2u)
{
    return positive(x) + positive(y);
}

verified unsigned condition_variable(unsigned x)
    ensures (result == x)
{
    if (const bool p = positive(x)) {
        return x;
    }
    return x;
}

verified unsigned owed_rightly(unsigned x)
    ensures (result <= 1u)
{
    if (x < 10u && small(x)) {
        return 1u;
    }
    return 0u;
}

verified unsigned wrapped(unsigned x)
    ensures (result == 0u || result == 4294967295u)
{
    return positive(x) - 1u;
}

verified int shifted(unsigned x)
    ensures (result == -1 || result == -2)
{
    return positive(x) - 2;
}

verified int doubled(unsigned x, int y)
    expects (y >= 0 && y < 1000)
    ensures (result == y || result == 2 * y)
{
    return (positive(x) + 1) * y;
}

verified int scaled(unsigned x, int y)
    ensures (result == y || result == 0)
{
    return positive(x) * y;
}

verified unsigned compared(unsigned x)
    ensures ((x > 0u && result == 1u) || (x == 0u && result == 0u))
{
    if (positive(x) == 1) {
        return 1u;
    }
    return 0u;
}

verified unsigned differ(unsigned x, unsigned y)
    ensures ((x == 0u && y == 0u) ==> result == 0u)
{
    if (positive(x) != positive(y)) {
        return 1u;
    }
    return 0u;
}

verified unsigned nested(unsigned x)
    ensures (result <= 1u)
{
    if (positive(positive(x) ? x : 0u)) {
        return 1u;
    }
    return 0u;
}

verified unsigned switched(unsigned x)
    ensures ((x > 0u && result == 1u) || (x == 0u && result == 0u))
{
    switch (static_cast<unsigned>(positive(x))) {
        case 1u:
            return 1u;
        default:
            return 0u;
    }
}

verified unsigned chosen(unsigned x)
    ensures (result > 0u)
{
    return positive(x) ? x : 1u;
}

verified unsigned looped(unsigned n)
    expects (n < 100u)
    ensures (result == n)
{
    unsigned i = 0u;
    while (below(i, n))
        invariant (i <= n)
        decreases (n - i)
    {
        i = i + 1u;
    }
    return i;
}

verified unsigned counted(unsigned n)
    expects (n < 100u)
    ensures (result == n + 1u)
{
    unsigned i = 0u;
    while (below(i++, n))
        invariant (i <= n)
        decreases (n - i)
    {
    }
    return i;
}

verified unsigned assigned(unsigned x)
    ensures (result == 0u)
{
    unsigned y = x;
    if (positive(y = 0u)) {
        return y;
    }
    return y;
}

verified unsigned tallied(unsigned x, unsigned y)
    ensures (result <= 2u)
{
    unsigned count = 0u;
    count += positive(x);
    count += positive(y);
    return count;
}

enum class Mode : unsigned { off = 0u, on = 1u, standby = 2u };

struct Bits {
    unsigned low : 4;
    unsigned high : 4;
};

struct Flags {
    bool ready : 1;
    Mode mode : 2;
    int delta : 5;
};

struct Wide {
    int s : 32;
    unsigned u : 32;
};

verified unsigned later_write(unsigned x)
    expects (x < 16u)
    ensures (result == x)
{
    Bits bits{0u, 0u};
    auto& [low, high] = bits;
    bits.low = x;
    return low;
}

verified unsigned copy_later_write(unsigned x)
    expects (x < 16u)
    ensures (result == 0u)
{
    Bits bits{0u, 0u};
    auto [low, high] = bits;
    bits.low = x;
    return low;
}

verified unsigned widest_store(unsigned x)
    ensures (result == 15u)
{
    Bits bits{0u, 0u};
    auto& [low, high] = bits;
    low = 15u;
    return bits.low;
}

verified int signed_read(int x)
    expects (x >= -16 && x <= 15)
    ensures (result == x)
{
    Flags flags{false, Mode::off, 0};
    auto& [ready, mode, delta] = flags;
    delta = x;
    return flags.delta;
}

verified unsigned enum_store(unsigned x)
    ensures (result == 2u)
{
    Flags flags{false, Mode::off, 0};
    auto& [ready, mode, delta] = flags;
    mode = Mode::standby;
    return static_cast<unsigned>(flags.mode);
}

verified unsigned swapped(unsigned x)
    expects (x < 16u)
    ensures (result == 0u)
{
    Bits bits{x, 0u};
    auto& [low, high] = bits;
    return high;
}

verified int ready_read(bool b)
    ensures ((b && result == 1) || (!b && result == 0))
{
    Flags flags{b, Mode::off, 0};
    auto& [ready, mode, delta] = flags;
    return ready ? 1 : 0;
}

verified unsigned binding_looped(unsigned n)
    expects (n < 10u)
    ensures (result == n)
{
    Bits bits{0u, 0u};
    auto& [low, high] = bits;
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n && low <= 15u)
        decreases (n - i)
    {
        i = i + 1u;
        low = (low + 1u) % 16u;
    }
    return i;
}

verified int signed_increment(int x)
    expects (x < 100)
    ensures (result == x + 1)
{
    Wide w{x, 0u};
    auto& [s, u] = w;
    ++s;
    return w.s;
}

verified unsigned unsigned_increment(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    Wide w{0, x};
    auto& [s, u] = w;
    ++u;
    return w.u;
}

verified unsigned const_binding(unsigned x)
    ensures (result == x)
{
    Wide w{0, 0u};
    const auto& [s, u] = w;
    w.u = x;
    return u;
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
    const unsigned values[] = {0u, 1u, 3u, 9u, 11u, 999u};
    for (const unsigned x : values) {
        for (const unsigned y : values) {
            const bool b = x > 0u;
            const unsigned select = selected(b, x, y);
            check("selected", x, select, (b && select == x) || (!b && select == y));
            check("summed", x, summed(x, y), summed(x, y) <= 2u);
            const int yi = static_cast<int>(y);
            check("doubled", x, doubled(x, yi), doubled(x, yi) == yi || doubled(x, yi) == 2 * yi);
            check("scaled", x, scaled(x, yi), scaled(x, yi) == yi || scaled(x, yi) == 0);
            check("differ", x, differ(x, y), !(x == 0u && y == 0u) || differ(x, y) == 0u);
            check("tallied", x, tallied(x, y), tallied(x, y) <= 2u);
        }
        check("stale", x, stale(x), stale(x) <= 1u);
        check("condition_variable", x, condition_variable(x), condition_variable(x) == x);
        check("owed_rightly", x, owed_rightly(x), owed_rightly(x) <= 1u);
        check("wrapped", x, wrapped(x), wrapped(x) == 0u || wrapped(x) == 4294967295u);
        check("shifted", x, shifted(x), shifted(x) == -1 || shifted(x) == -2);
        const unsigned expected = x > 0u ? 1u : 0u;
        check("compared", x, compared(x), compared(x) == expected);
        check("nested", x, nested(x), nested(x) == expected);
        check("switched", x, switched(x), switched(x) == expected);
        check("chosen", x, chosen(x), chosen(x) > 0u);
        check("assigned", x, assigned(x), assigned(x) == 0u);
        check("const_binding", x, const_binding(x), const_binding(x) == x);
        if (x < 100u) {
            check("looped", x, looped(x), looped(x) == x);
            check("counted", x, counted(x), counted(x) == x + 1u);
            check("signed_increment", x, signed_increment(static_cast<int>(x)),
                  signed_increment(static_cast<int>(x)) == static_cast<int>(x) + 1);
            check("unsigned_increment", x, unsigned_increment(x), unsigned_increment(x) == x + 1u);
        }
        if (x < 16u) {
            check("later_write", x, later_write(x), later_write(x) == x);
            check("copy_later_write", x, copy_later_write(x), copy_later_write(x) == 0u);
            check("swapped", x, swapped(x), swapped(x) == 0u);
        }
        if (x < 10u) {
            check("binding_looped", x, binding_looped(x), binding_looped(x) == x);
        }
        check("widest_store", x, widest_store(x), widest_store(x) == 15u);
        check("enum_store", x, enum_store(x), enum_store(x) == 2u);
    }
    for (int x = -16; x <= 15; ++x) {
        check("signed_read", x, signed_read(x), signed_read(x) == x);
    }
    check("signed_increment", -2147483647 - 1, signed_increment(-2147483647 - 1),
          signed_increment(-2147483647 - 1) == -2147483647);
    check("ready_read", 1, ready_read(true), ready_read(true) == 1);
    check("ready_read", 0, ready_read(false), ready_read(false) == 0);
    std::printf("%u failures, digest %llu\n", failures, digest);
    return failures == 0u ? 0 : 1;
}
