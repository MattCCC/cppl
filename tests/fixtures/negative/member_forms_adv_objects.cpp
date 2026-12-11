// SPEC: CLASS-012, CLASS-015, CONSTRUCT-061
// Objects C++ evaluates and discards for a static call, attacked (SPEC.md
// CLASS-012, CLASS-015, CONSTRUCT-061). A static `operator()` is called
// through a call's result that writes a counter, and a static member through
// another such call and through a temporary of a class with data; static
// `operator()` and `operator[]` through a comma expression whose left operand
// writes; static `operator()` through an element its subscript increments,
// through `*p` and a static member through `p->` of a pointer nothing shows
// readable; and an rvalue explicit object through `std::move`. Each is
// refused by name. A by-value explicit object through a temporary is claimed
// to drain another local of the same value, and the claim is refused. The
// forms the language does model are in `member_forms_adversarial.cpp`.
#include <utility>

struct Twice {
    static verified unsigned operator()(unsigned x)
        expects (x < 1000u)
        ensures (result == x + x)
    {
        return x + x;
    }
};

struct Successor {
    static verified unsigned operator[](unsigned i)
        expects (i < 1000u)
        ensures (result == i + 1u)
    {
        return i + 1u;
    }
};

struct Tool {
    unsigned uses;

    static verified unsigned scale(unsigned x)
        expects (x < 1000u)
        ensures (result == x * 3u)
    {
        return x * 3u;
    }
};

struct Counter {
    unsigned count;

    verified unsigned drain(this Counter self)
        ensures (result == 0u)
    {
        self.count = 0u;
        return self.count;
    }

    verified unsigned take(this Counter&& self)
        expects (self.count < 100u)
        ensures (result == old(self.count) + 1u)
    {
        self.count = self.count + 1u;
        return self.count;
    }
};

verified Twice pick(unsigned& c)
    expects (c < 100u)
    ensures (c == old(c) + 1u)
{
    c = c + 1u;
    return Twice{};
}

verified Tool tool(unsigned& c)
    expects (c < 100u)
    ensures (c == old(c) + 1u)
{
    c = c + 1u;
    return Tool{0u};
}

verified unsigned picked(unsigned x)
    expects (x < 100u)
    ensures (result == 0u)
{
    unsigned c = 0u;
    const unsigned r = pick(c)(x);
    return c + r - r;
}

verified unsigned tooled(unsigned x)
    expects (x < 100u)
    ensures (result == 0u)
{
    unsigned c = 0u;
    const unsigned r = tool(c).scale(x);
    return c + r - r;
}

verified unsigned data_object(unsigned x)
    expects (x < 100u)
    ensures (result == x * 3u)
{
    return Tool{7u}.scale(x);
}

verified unsigned comma_object(unsigned x)
    expects (x < 100u)
    ensures (result == 0u)
{
    unsigned c = 0u;
    Twice t{};
    const unsigned r = (c = 5u, t)(x);
    return c + r - r;
}

verified unsigned subscript_effect(unsigned x)
    expects (x < 100u)
    ensures (result == 0u)
{
    unsigned c = 0u;
    Successor s{};
    const unsigned r = (c = 9u, s)[x];
    return c + r - r;
}

verified unsigned indexed_object(unsigned x)
    expects (x < 100u)
    ensures (result == 0u)
{
    unsigned i = 0u;
    Twice ts[2] = {};
    const unsigned r = ts[i++](x);
    return i + r - r;
}

verified unsigned through_null(Twice* p, unsigned x)
    expects (x < 100u)
    ensures (result == x + x)
{
    return (*p)(x);
}

verified unsigned through_arrow(Tool* p, unsigned x)
    expects (x < 100u)
    ensures (result == x * 3u)
{
    return p->scale(x);
}

verified unsigned temp_drain(unsigned v)
    ensures (result == 0u)
{
    Counter c{v};
    const unsigned r = Counter{v}.drain();
    return c.count + r;
}

verified unsigned taken(unsigned v)
    expects (v < 50u)
    ensures (result == v + v + 1u)
{
    Counter c{v};
    const unsigned r = std::move(c).take();
    return c.count + r;
}
