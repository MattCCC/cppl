// SPEC: REFINEOBL-002, REFINE-055
//
// A local or a by-value parameter whose type states a refinement of the whole
// object owes it of the value its initialization leaves and of the value every
// update leaves: an assignment to a member, a compound update, an increment, a
// call writing a member through a reference or the object as a member
// function's implicit object, an assignment of the whole or of a refined
// member, a write through a structured binding and an element's write; a call
// writing the object owes it of what it leaves even where a later write in the
// same expression, or the return, follows it. A member of a class, written by
// its constructor or its member functions, owes it likewise; each such function
// may suppose it of the member at entry and its callers of the member at exit.
// Each contract is proven; the refused twins are `negative/refined_object_*.cpp`,
// driven by `negative/refined_objects.sh`.
#include <cstdio>

struct Pair {
    unsigned a;
    unsigned b;
};

type Ordered = Pair where (self.a <= self.b);

struct Holder {
    Ordered p;
    unsigned c;
};

struct Box {
    unsigned lo;
    unsigned hi;

    verified void widen()
        expects (hi < 1000u)
        ensures (lo == old(lo) && hi == old(hi) + 1u)
    {
        ++hi;
    }
};

type Span = Box where (self.lo <= self.hi);

verified void bump(unsigned& v)
    expects (v < 1000u)
    ensures (v == old(v) + 1u)
{
    ++v;
}

verified unsigned take(unsigned& v)
    expects (v < 1000u)
    ensures (v == old(v) + 1u && result == old(v) + 1u)
{
    ++v;
    return v;
}

verified Pair touch(unsigned& v)
    expects (v < 1000u)
    ensures (v == old(v) + 1u && result.a == old(v) && result.b == old(v))
{
    const unsigned was = v;
    ++v;
    return Pair{was, was};
}

// Each update keeps the order, so each owes it and each is proven.
verified unsigned kept(unsigned x)
    expects (x < 100u)
    ensures (result == x + x + 3u)
{
    Ordered o{x, x + 1u};
    o.b = x + 2u;
    o.a += 1u;
    ++o.b;
    bump(o.b);
    o = Pair{x, x + 3u};
    return o.a + o.b;
}

// A by-value parameter is the callee's own object, updated as a local is.
verified unsigned kept_parameter(Ordered o)
    ensures (result == o.b)
{
    o.a = 0u;
    return o.b;
}

// A member of a refined record type owes it at each update of the member.
verified unsigned held(unsigned x)
    expects (x < 100u)
    ensures (result == x + x)
{
    Holder h{{x, x + 1u}, 0u};
    h.p.b = x + 4u;
    h.p = Pair{x, x};
    return h.p.a + h.p.b + h.c;
}

// A name a reference binding declares writes the object's member.
verified unsigned bound(unsigned x)
    expects (x < 100u)
    ensures (result == x + x + 2u)
{
    Ordered o{x, x + 1u};
    auto& [a, b] = o;
    a = x + 1u;
    return o.a + b;
}

// A member function's write is an update of its implicit object.
verified unsigned widened(unsigned x)
    expects (x < 100u)
    ensures (result == 1u)
{
    Span s{x, x};
    s.widen();
    return s.hi - s.lo;
}

// Each iteration's write owes the order; the head owes nothing more.
verified unsigned climbed(unsigned n)
    expects (n < 100u)
    ensures (result == n)
{
    Ordered o{0u, n};
    while (o.a < o.b)
        invariant (o.a <= o.b && o.b == n)
        decreases (o.b - o.a)
    {
        ++o.a;
    }
    return o.a;
}

// An iteration's writes each owe the order, so an invariant need not restate
// it of the head.
verified unsigned reset(unsigned n)
    expects (n < 100u)
    ensures (result == n)
{
    Ordered o{0u, n};
    unsigned i = 0u;
    while (i < 3u)
        invariant (i <= 3u && o.b == n)
        decreases (3u - i)
    {
        o.a = 0u;
        ++i;
    }
    return o.b;
}

// Two writes in one statement are two updates, each owing the order.
verified unsigned both(unsigned x)
    expects (x < 100u)
    ensures (result == x + x + 2u)
{
    Ordered o{x, x};
    o.b = x + 1u, o.a = x + 1u;
    return o.a + o.b;
}

// An element of an array of a refined record type owes it at its write.
verified unsigned elements(unsigned x)
    expects (x < 100u)
    ensures (result == x + x)
{
    Ordered held[2] = {{x, x}, {0u, x}};
    held[1].a = x;
    return held[0].a + held[1].a;
}

// A call in an assigned value, in a whole assignment, in a return and
// discarded by a comma updates the object it writes, and owes the order of
// what it leaves before anything after it writes the object again.
verified unsigned taken(unsigned x)
    expects (x < 100u)
    ensures (result == x + x + 2u)
{
    Ordered o{x, x + 1u};
    o.b = take(o.a);
    return o.a + o.b;
}

verified unsigned touched(unsigned x)
    expects (x < 100u)
    ensures (result == x + x)
{
    Ordered o{x, x + 1u};
    o = touch(o.a);
    return o.a + o.b;
}

verified unsigned returned(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    Ordered o{x, x + 1u};
    return take(o.a);
}

verified unsigned discarded(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    Ordered o{x, x + 1u};
    if ((bump(o.a), o.a = x) == x) {
        return o.b;
    }
    return 0u;
}

// A constructor owes the order once the member's initialization completes, and
// each member function at each write; `gap` needs it at entry to subtract.
class Gauge {
  public:
    verified Gauge(unsigned x)
        expects (x < 100u)
        ensures (level.a == x && level.b == x + 1u && reads == 0u)
        : level{x, x + 1u}, reads(0u)
    {}

    verified void raise()
        expects (level.b < 1000u)
        ensures (level.a == old(level.a) && level.b == old(level.b) + 1u)
    {
        level.b = level.b + 1u;
    }

    verified void settle()
        ensures (level.b == old(level.b))
    {
        level.a = 0u;
    }

    verified unsigned gap() const
        ensures (result == level.b - level.a)
    {
        return level.b - level.a;
    }

    Ordered level;
    unsigned reads;
};

// The caller owes the order of `gap`'s object from what `raise` ensures.
verified unsigned gauged(unsigned x)
    expects (x < 100u)
    ensures (result == 2u)
{
    Gauge g(x);
    g.raise();
    return g.gap();
}

// `settle` states nothing of the member it writes but its order, which its
// caller supposes after it and owes again at `gap`.
verified unsigned settled(unsigned x)
    expects (x < 100u)
    ensures (result <= x + 1u)
{
    Gauge g(x);
    g.settle();
    return g.gap();
}

// A by-value parameter's refined member holds at entry.
verified unsigned held_parameter(Holder h)
    ensures (result <= h.p.b)
{
    return h.p.b - h.p.a;
}

int main() {
    std::printf("%u %u %u %u %u %u %u %u %u %u %u %u %u %u %u %u\n", kept(4u), kept_parameter(Pair{3u, 5u}), held(6u),
                bound(7u), widened(8u), climbed(9u), reset(11u), both(12u), elements(10u), taken(5u), touched(6u),
                returned(7u), discarded(8u), gauged(5u), held_parameter(Holder{{3u, 8u}, 1u}), settled(5u));
    return 0;
}
