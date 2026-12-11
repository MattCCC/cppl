// SPEC: REFINEOBL-002, REFINE-055, UNSAFE-004
// An object whose type refines the whole owes its refinement of what every
// update leaves, by whatever route: a pointer in an unsafe block, a reference
// to one member, a call in an `if` or `for` init-statement or a `for`
// increment, a conversion function, a call operator or a subscript writing
// the object, a constructor building it, and an update of an array whose type
// is refined, of its elements or of their members. A record a function
// returns owes the refinement of its member as the function returns, and
// again where the caller hands it on or stores it. Each leaves a value outside
// the refinement, so each is refused; the accepted twin is
// `fixtures/objects_adversarial.cpp`.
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
    ensures (result <= o.b)
{
    return o.b - o.a;
}

verified void bump(unsigned& v)
    expects (v < 1000u)
    ensures (v == old(v) + 1u)
{
    ++v;
}

verified unsigned through_pointer(unsigned x)
    expects (x < 100u)
    ensures (result <= x)
{
    Ordered o{x, x};
    unsafe {
        Pair* p = &o;
        p->a = x + 1u;
    }
    return gap(o);
}

verified unsigned member_reference(unsigned x)
    expects (x < 100u)
    ensures (result <= x)
{
    Ordered o{x, x};
    unsigned& r = o.a;
    r = x + 1u;
    return gap(o);
}

verified unsigned if_init(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    Ordered o{x, x};
    if (bump(o.a); x < 1000u) {
        return o.b;
    }
    return o.b;
}

verified unsigned for_init(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    Ordered o{x, x};
    for (bump(o.a); x < 1000u;) {
        return o.b;
    }
    return o.b;
}

verified unsigned for_increment(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    Ordered o{x, x};
    unsigned i = 0u;
    for (; i < 1u; bump(o.a))
        invariant (i <= 1u && o.b == x && o.a == x)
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
        ensures (result == value && reads == old(reads) + 1u)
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
    ensures (result <= 1u)
{
    return 1u - f.reads;
}

verified unsigned converted(unsigned x)
    expects (x < 10u)
    ensures (result <= 1u)
{
    Few c{x, 0u};
    const unsigned first = c;
    const unsigned second = c;
    return spare(c);
}

verified unsigned called(unsigned x)
    expects (x < 10u)
    ensures (result <= 1u)
{
    Few c{x, 0u};
    c(5u);
    return spare(c);
}

verified unsigned subscripted(unsigned x)
    expects (x < 10u)
    ensures (result <= 1u)
{
    Few c{x, 1u};
    const unsigned v = c[2u];
    return spare(c);
}

struct Range {
    unsigned lo;
    unsigned hi;

    verified Range(unsigned l, unsigned h)
        ensures (lo == l && hi == h) : lo(l), hi(h) {}
};

type Interval = Range where (self.lo <= self.hi);

verified unsigned width(Interval i)
    ensures (result <= i.hi)
{
    return i.hi - i.lo;
}

verified unsigned constructed(unsigned x)
    expects (x < 100u)
    ensures (result <= x)
{
    Interval i(x + 1u, x);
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
    ensures (result == 1u)
{
    Sorted s = {x, x + 1u};
    s[0] = x + 2u;
    s[0] = x;
    return distance(s[0], s[1]);
}

verified unsigned chained(unsigned x)
    expects (x < 100u)
    ensures (result == 0u)
{
    Chain c = {{x, x}, {x, x}};
    c[0].b = x + 1u;
    c[0].b = x;
    return distance(c[0].b, c[1].a);
}

verified Holder make(unsigned x)
    expects (x < 100u)
    ensures (result.c == 0u)
{
    return Holder{{x + 1u, x}, 0u};
}

verified Holder make_list(unsigned x)
    expects (x < 100u)
    ensures (result.c == 0u)
{
    return {{x + 1u, x}, 0u};
}

verified unsigned held(Holder h)
    ensures (result <= h.p.b)
{
    return h.p.b - h.p.a;
}

verified unsigned handed(unsigned x)
    expects (x < 100u)
    ensures (result <= x)
{
    return held(make(x));
}

verified unsigned stored(unsigned x)
    expects (x < 100u)
    ensures (result <= x)
{
    const Holder h = make_list(x);
    return h.p.b - h.p.a;
}

int main() {
    return 0;
}
