// SPEC: CONTRACT-011, CONTRACT-012, CLASS-005, CLASS-015, REFINEOBL-002, REFINE-055, CONSTRUCT-044
// Objects, attacked from the accepted side (`e2e/objects_adversarial.sh`).
// Each function is the true counterpart of a refused one in
// `negative/objects_adv_*.cpp`, driven by `negative/objects_adversarial.sh`:
// a destructor that runs at every exit of its block and at no exit of an inner
// loop or switch, handed what every route left in its object; an object whose
// type refines the whole, updated by every route the refused twins take but
// within its refinement; braced and designated mem-initializers reading only
// members initialized before them; bit-fields given values of their width; a
// prefix base whose members take their default member initializers; and
// three-way comparisons of operands C++ promotes to `int`. Each is proven, and
// the program checks each claim against what it computes.
#include <cstdio>
#if __cplusplus >= 202002L
#include <compare>
#endif

// SPEC: CONTRACT-012, CLASS-005, STMT-008
struct Lock {
    unsigned held;

    verified ~Lock()
        expects (held == 0u)
    {}
};

verified void lower(unsigned& v)
    ensures (v == 0u)
{
    v = 0u;
}

verified unsigned nested_break(unsigned count)
    ensures (result <= count)
{
    unsigned total = 0u;
    while (total < count)
        invariant (total <= count)
        decreases (count - total)
    {
        {
            Lock lock{1u};
            if (total == 1u) {
                lock.held = 0u;
                break;
            }
            lock.held = 0u;
        }
        total = total + 1u;
    }
    return total;
}

verified unsigned switch_body(unsigned value)
    ensures (result == value)
{
    switch (value) {
        default:
            Lock lock{0u};
            break;
    }
    return value;
}

verified unsigned case_body(unsigned value)
    ensures (result == value)
{
    switch (value)
    case 1u:
        Lock lock{0u};
    return value;
}

verified unsigned do_continue(unsigned count)
    expects (count < 10u)
    ensures (result >= 1u)
{
    unsigned total = 0u;
    do
        invariant (total <= 10u)
        decreases (10u - total)
    {
        total = total + 1u;
        Lock lock{1u};
        if (total < count) {
            lock.held = 0u;
            continue;
        }
        lock.held = 0u;
    } while (total < count);
    return total;
}

verified unsigned switch_in_loop(unsigned count)
    ensures (result <= count)
{
    unsigned total = 0u;
    while (total < count)
        invariant (total <= count)
        decreases (count - total)
    {
        Lock lock{1u};
        switch (total) {
            case 1u:
                lock.held = 0u;
                return total;
            default:
                break;
        }
        lock.held = 0u;
        total = total + 1u;
    }
    return total;
}

// An inner loop's `continue` and `break`, and a switch's `break`, leave no
// block the lock is declared in, so the lock may still be held there.
verified unsigned inner_continue(unsigned n)
    expects (n < 5u)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        Lock lock{1u};
        unsigned j = 0u;
        while (j < 2u)
            invariant (j <= 2u)
            decreases (2u - j)
        {
            j = j + 1u;
            continue;
        }
        lock.held = 0u;
        i = i + 1u;
    }
    return i;
}

verified unsigned inner_break(unsigned n)
    expects (n < 5u)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        Lock lock{1u};
        for (unsigned j = 0u; j < 2u; j = j + 1u)
            invariant (j <= 2u)
            decreases (2u - j)
        {
            break;
        }
        lock.held = 0u;
        i = i + 1u;
    }
    return i;
}

verified unsigned switch_break(unsigned value)
    ensures (result == value)
{
    {
        Lock lock{1u};
        switch (value) {
            case 0u:
                break;
            default:
                break;
        }
        lock.held = 0u;
    }
    return value;
}

verified unsigned inner_block_continue(unsigned n)
    expects (n < 5u)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        Lock outer{1u};
        i = i + 1u;
        {
            Lock inner{0u};
            if (i < n) {
                outer.held = 0u;
                continue;
            }
        }
        outer.held = 0u;
    }
    return i;
}

// Every route that writes the lock is followed to the destructor.
verified unsigned constant(unsigned value)
    ensures (result == value)
{
    const Lock lock{0u};
    return value;
}

verified unsigned called(unsigned value)
    ensures (result == value)
{
    Lock lock{1u};
    lower(lock.held);
    return value;
}

verified unsigned unsafe_written(unsigned value)
    ensures (result == value)
{
    Lock lock{0u};
    unsafe {
        Lock* p = &lock;
        p->held = 1u;
    }
    lock.held = 0u;
    return value;
}

verified unsigned returned_write(unsigned value)
    ensures (result == 0u)
{
    Lock lock{1u};
    return lock.held = 0u;
}

verified unsigned bound_alias(unsigned value)
    ensures (result == value)
{
    Lock lock{0u};
    auto& [h] = lock;
    h = 1u;
    h = 0u;
    return value;
}

// SPEC: REFINEOBL-002, REFINE-055
struct Pair {
    unsigned a;
    unsigned b;
};

type Ordered = Pair where (self.a <= self.b);

struct Holder {
    Ordered p;
    unsigned c;
};

verified unsigned gap(Ordered o)
    ensures (result == o.b - o.a)
{
    return o.b - o.a;
}

verified void bump(unsigned& v)
    expects (v < 1000u)
    ensures (v == old(v) + 1u)
{
    ++v;
}

verified unsigned member_reference(unsigned x)
    expects (x < 100u)
    ensures (result == 5u)
{
    Ordered o{x, x};
    unsigned& r = o.b;
    r = x + 5u;
    return gap(o);
}

verified unsigned if_init(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    Ordered o{x, x};
    if (bump(o.b); x < 1000u) {
        return o.b;
    }
    return o.b;
}

verified unsigned for_init(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    Ordered o{x, x};
    for (bump(o.b); x < 1000u;)
        decreases (1u)
    {
        return o.b;
    }
    return o.b;
}

verified unsigned for_increment(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    Ordered o{x, x};
    unsigned i = 0u;
    for (; i < 1u; bump(o.b))
        invariant (i <= 1u && o.a == x && o.b == x + i)
        decreases (1u - i)
    {
        i = i + 1u;
    }
    return o.b;
}

struct Counted {
    unsigned value;
    unsigned reads;

    verified operator unsigned()
        expects (reads < 100u)
        ensures (result == value && value == old(value) && reads == old(reads) + 1u)
    {
        reads = reads + 1u;
        return value;
    }

    verified void operator()(unsigned amount)
        expects (reads < 100u && amount < 100u)
        ensures (reads == old(reads) + amount && value == old(value))
    {
        reads = reads + amount;
    }

    verified unsigned operator[](unsigned index)
        expects (reads < 100u)
        ensures (result == value + index && reads == old(reads) + 1u && value == old(value))
    {
        reads = reads + 1u;
        return value + index;
    }
};

type Few = Counted where (self.reads <= 1u);

verified unsigned spare(Few f)
    ensures (result == 1u - f.reads)
{
    return 1u - f.reads;
}

verified unsigned converted(unsigned x)
    expects (x < 10u)
    ensures (result == x)
{
    Few c{x, 0u};
    const unsigned first = c;
    return first;
}

verified unsigned called_once(unsigned x)
    expects (x < 10u)
    ensures (result == 0u)
{
    Few c{x, 0u};
    c(1u);
    return spare(c);
}

verified unsigned subscripted(unsigned x)
    expects (x < 10u)
    ensures (result == x + 2u)
{
    Few c{x, 0u};
    const unsigned v = c[2u];
    return v + spare(c);
}

struct Range {
    unsigned lo;
    unsigned hi;

    verified Range(unsigned l, unsigned h)
        ensures (lo == l && hi == h)
        : lo(l), hi(h)
    {}
};

type Interval = Range where (self.lo <= self.hi);

verified unsigned width(Interval i)
    ensures (result == i.hi - i.lo)
{
    return i.hi - i.lo;
}

verified unsigned constructed(unsigned x)
    expects (x < 100u)
    ensures (result == 1u)
{
    Interval i(x, x + 1u);
    return width(i);
}

using Two = unsigned[2];
type Sorted = Two where (self[0] <= self[1]);
using Orders = Ordered[2];
type Chain = Orders where (self[0].b <= self[1].a);

verified unsigned distance(unsigned lo, unsigned hi)
    expects (lo <= hi)
    ensures (result == hi - lo)
{
    return hi - lo;
}

verified unsigned sorted(unsigned x)
    expects (x < 100u)
    ensures (result == 3u)
{
    Sorted s = {x, x + 1u};
    s[1] = x + 3u;
    return distance(s[0], s[1]);
}

verified unsigned chained(unsigned x)
    expects (x < 100u)
    ensures (result == 2u)
{
    Chain c = {{x, x}, {x, x}};
    c[1].b = x + 2u;
    c[1].a = x + 2u;
    return distance(c[0].b, c[1].a);
}

verified Holder make(unsigned x)
    expects (x < 100u)
    ensures (result.p.a == x && result.p.b == x + 1u && result.c == 0u)
{
    return Holder{{x, x + 1u}, 0u};
}

verified unsigned held(Holder h)
    ensures (result == h.p.b - h.p.a)
{
    return h.p.b - h.p.a;
}

verified unsigned handed(unsigned x)
    expects (x < 100u)
    ensures (result == 1u)
{
    return held(make(x));
}

// A refined record's own default member initializers are a value of it.
struct Right {
    unsigned a = 2u;
    unsigned b = 5u;
};

type RightOrdered = Right where (self.a <= self.b);

struct Nested {
    RightOrdered w;
    unsigned c;
};

verified unsigned right_gap(RightOrdered o)
    ensures (result == o.b - o.a)
{
    return o.b - o.a;
}

verified unsigned value_initialized()
    ensures (result == 3u)
{
    RightOrdered w{};
    return right_gap(w);
}

verified unsigned left_empty()
    ensures (result == 3u)
{
    Nested n{{}, 1u};
    return right_gap(n.w);
}

verified unsigned left_out()
    ensures (result == 3u)
{
    Nested n{};
    return right_gap(n.w);
}

// SPEC: CONTRACT-011, CLASS-004, DEFINEDBEHAVIOR-010, DECLCOVER-011
// A braced mem-initializer may read a member initialized before it, its own
// earlier member included.
struct Point {
    unsigned x;
    unsigned y = 7u;
};

struct Earlier {
    Point from;
    Point to;

    verified Earlier(unsigned start)
        expects (start < 100u)
        ensures (from.x == start && from.y == start && to.x == start && to.y == start)
        : from{start, from.x}, to{from.x, from.y}
    {}
};

verified unsigned earlier(unsigned start)
    expects (start < 100u)
    ensures (result == start * 4u)
{
    const Earlier e(start);
    return e.from.x + e.from.y + e.to.x + e.to.y;
}

struct Bits {
    unsigned low : 3;
    unsigned high : 5;
};

struct Direct {
    unsigned low : 3;
    unsigned rest;

    verified Direct(unsigned x)
        expects (x < 8u)
        ensures (low == x && rest == 0u)
        : low(x), rest(0u)
    {}
};

struct Member {
    Bits bits;
    unsigned c;

    verified Member(unsigned x)
        expects (x < 8u)
        ensures (bits.low == x && bits.high == 0u && c == 0u)
        : bits{x, 0u}, c(0u)
    {}
};

struct Braced {
    unsigned low : 3;

    verified Braced(unsigned x)
        expects (x < 8u)
        ensures (low == x)
        : low{x}
    {}
};

verified unsigned widths(unsigned x)
    expects (x < 8u)
    ensures (result == x * 3u)
{
    const Direct d(x);
    const Member m(x);
    const Braced b(x);
    return d.low + m.bits.low + b.low;
}

struct Small {
    int small : 2;
};

verified bool small_negative()
    ensures (result)
{
    Small s{0};
    s.small = -2;
    return s.small - 1 < -2;
}

struct Wide {
    unsigned long long narrow : 20;
    unsigned long long wide : 40;
};

verified bool narrow_promoted(Wide w)
    expects (w.narrow == 0u)
    ensures (result)
{
    return w.narrow - 1 < 0;
}

verified bool wide_unpromoted(Wide w)
    expects (w.wide == 0u)
    ensures (!result)
{
    return w.wide - 1 < 0;
}

// SPEC: CLASS-015, CONSTRUCT-148
struct Base {
    unsigned low;
    unsigned high = 9u;
};

struct Triple : Base {
    unsigned middle = 5u;
};

struct Quad : Triple {
    unsigned last;
};

verified unsigned weigh(const Base& base)
    expects (base.low < 10u && base.high < 10u)
    ensures (result == base.high * 10u + base.low)
{
    return base.high * 10u + base.low;
}

verified unsigned base_defaults(unsigned v)
    expects (v < 10u)
    ensures (result == 3u * (90u + v + 5u))
{
    const Triple t{{v}};
    const Quad q{{{v}}};
    const Quad e{{}, v};
    return weigh(t) + t.middle + weigh(q) + q.middle + q.last + weigh(e) + e.middle + e.last;
}

#if __cplusplus >= 202002L
// SPEC: CONSTRUCT-044, ARITH-006, ARITH-003
struct Narrow {
    unsigned low : 3;
};

enum Byte : unsigned char { big = 200 };

verified bool short_order(short a, unsigned short b)
    expects (a == -1 && b == 65535u)
    ensures (result)
{
    return (a <=> b) < 0;
}

verified bool bit_order(Narrow bits, int m)
    expects (bits.low == 0u && m == -1)
    ensures (result)
{
    return (bits.low <=> m) > 0;
}

verified bool enum_order(Byte s, int m)
    expects (s == big && m == -1)
    ensures (result)
{
    return (s <=> m) > 0;
}

verified bool char_order(signed char a, unsigned char b)
    expects (a == -1 && b == 255u)
    ensures (result)
{
    return (a <=> b) < 0;
}

// SPEC: CONTRACT-011, REFINE-055
struct Designated {
    Point from;
    Point to;

    verified Designated(unsigned start)
        expects (start < 100u)
        ensures (from.x == 0u && from.y == start && to.x == 5u && to.y == 7u)
        : from{.y = start}, to{.x = 5u}
    {}
};

verified unsigned designated(unsigned start)
    expects (start < 100u)
    ensures (result == start + 12u)
{
    const Designated d(start);
    Nested n{.c = 1u};
    return d.from.x + d.from.y + d.to.x + d.to.y + right_gap(n.w) - 3u;
}
#endif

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
        check("nested_break", x, nested_break(x), nested_break(x) == (x > 1u ? 1u : x));
        check("switch_body", x, switch_body(x), switch_body(x) == x);
        check("case_body", x, case_body(x), case_body(x) == x);
        check("do_continue", x, do_continue(x), do_continue(x) == (x > 1u ? x : 1u));
        check("switch_in_loop", x, switch_in_loop(x), switch_in_loop(x) == (x > 1u ? 1u : x));
        check("inner_continue", x, inner_continue(x % 5u), inner_continue(x % 5u) == x % 5u);
        check("inner_break", x, inner_break(x % 5u), inner_break(x % 5u) == x % 5u);
        check("switch_break", x, switch_break(x), switch_break(x) == x);
        check("inner_block_continue", x, inner_block_continue(x % 5u), inner_block_continue(x % 5u) == x % 5u);
        check("constant", x, constant(x), constant(x) == x);
        check("called", x, called(x), called(x) == x);
        check("unsafe_written", x, unsafe_written(x), unsafe_written(x) == x);
        check("returned_write", x, returned_write(x), returned_write(x) == 0u);
        check("bound_alias", x, bound_alias(x), bound_alias(x) == x);
        check("member_reference", x, member_reference(x), member_reference(x) == 5u);
        check("if_init", x, if_init(x), if_init(x) == x + 1u);
        check("for_init", x, for_init(x), for_init(x) == x + 1u);
        check("for_increment", x, for_increment(x), for_increment(x) == x + 1u);
        check("converted", x, converted(x), converted(x) == x);
        check("called_once", x, called_once(x), called_once(x) == 0u);
        check("subscripted", x, subscripted(x), subscripted(x) == x + 2u);
        check("constructed", x, constructed(x), constructed(x) == 1u);
        check("sorted", x, sorted(x), sorted(x) == 3u);
        check("chained", x, chained(x), chained(x) == 2u);
        check("handed", x, handed(x), handed(x) == 1u);
        check("earlier", x, earlier(x), earlier(x) == x * 4u);
        check("widths", x, widths(x), widths(x) == x * 3u);
        check("base_defaults", x, base_defaults(x), base_defaults(x) == 3u * (95u + x));
#if __cplusplus >= 202002L
        check("designated", x, designated(x), designated(x) == x + 12u);
#endif
    }
    check("value_initialized", 0u, value_initialized(), value_initialized() == 3u);
    check("left_empty", 0u, left_empty(), left_empty() == 3u);
    check("left_out", 0u, left_out(), left_out() == 3u);
    check("small_negative", 0u, small_negative() ? 1u : 0u, small_negative());
    const Wide w{0u, 0u};
    check("narrow_promoted", 0u, narrow_promoted(w) ? 1u : 0u, narrow_promoted(w));
    check("wide_unpromoted", 0u, wide_unpromoted(w) ? 1u : 0u, !wide_unpromoted(w));
#if __cplusplus >= 202002L
    check("short_order", 0u, short_order(-1, 65535u) ? 1u : 0u, short_order(-1, 65535u));
    check("bit_order", 0u, bit_order(Narrow{0u}, -1) ? 1u : 0u, bit_order(Narrow{0u}, -1));
    check("enum_order", 0u, enum_order(big, -1) ? 1u : 0u, enum_order(big, -1));
    check("char_order", 0u, char_order(-1, 255u) ? 1u : 0u, char_order(-1, 255u));
#endif
    std::printf("%u failures, digest %llu\n", failures, digest);
    return failures == 0u ? 0 : 1;
}
