// Refused twin of fixtures/operator_calls.cpp (tests/negative/refused_twins.sh): the same
// program, except that fourth subscripts its progression at 2, not 3.
//
// Member function calls written another way (SPEC.md CONSTRUCT-056,
// CONSTRUCT-061, CONSTRUCT-063): an overloaded subscript, `p[i]`, a call
// operator, `a(x)`, and a conversion function, `unsigned(w)`, of the program's
// own classes. Each runs a verified member function on its object, and is
// verified as the member call `p.operator[](i)`, `a.operator()(x)` or
// `w.operator unsigned()` is: the callee's contract composed at the call, its
// object's members the arguments of its implicit object, and what it writes of
// that object given the post-state its contract states. Nothing here changes
// the program: the classes erase to themselves, operator for operator.
//
// The refusals, each with its exact diagnostic, are in
// negative/operator_calls.sh.
#include <cstdio>

// SPEC: CONSTRUCT-056
struct Progression {
    unsigned start;
    unsigned step;

    verified unsigned operator[](unsigned index) const
        expects (start < 1000u && step < 1000u && index < 1000u)
        ensures (result == start + step * index)
    {
        return start + step * index;
    }

    // The subscript of the caller's own implicit object.
    verified unsigned third() const
        expects (start < 10u && step < 10u)
        ensures (result == start + step * 2u)
    {
        return (*this)[2u];
    }
};

struct Holder {
    unsigned tag;
    Progression progression;
};

verified unsigned fourth(Progression p)
    expects (p.start < 10u && p.step < 10u)
    ensures (result == p.start + p.step * 3u)
{
    return p[2u];
}

// The subscript of a member object.
verified unsigned second(Holder h)
    expects (h.progression.start < 10u && h.progression.step < 10u)
    ensures (result == h.progression.start + h.progression.step)
{
    return h.progression[1u];
}

// SPEC: CONSTRUCT-061
struct Adder {
    unsigned base;

    verified unsigned operator()(unsigned x, unsigned y = 1u) const
        expects (base < 100u && x < 100u && y < 100u)
        ensures (result == base + x + y)
    {
        return base + x + y;
    }
};

// A call operator's default argument is evaluated where the call is made, as
// any function's is (SPEC.md R.16).
verified unsigned add_one(Adder a, unsigned x)
    expects (a.base < 10u && x < 10u)
    ensures (result == a.base + x + 1u)
{
    return a(x);
}

verified unsigned add_both(Adder a, unsigned x)
    expects (a.base < 10u && x < 10u)
    ensures (result == a.base + x + 2u)
{
    return a(x, 2u);
}

// A call operator that writes its object leaves it at the post-state its
// contract states, and is a statement of its own.
struct Tally {
    unsigned count;

    verified void operator()(unsigned amount)
        expects (count < 1000u && amount < 1000u)
        ensures (count == old(count) + amount)
    {
        count = count + amount;
    }
};

verified unsigned tallied(unsigned a, unsigned b)
    expects (a < 100u && b < 100u)
    ensures (result == a + b)
{
    Tally t{0u};
    t(a);
    t(b);
    return t.count;
}

// SPEC: CONSTRUCT-063
struct Wrapped {
    unsigned value;

    verified operator unsigned() const
        ensures (result == value)
    {
        return value;
    }
};

// An implicit conversion, and the explicit ones: a cast and a functional
// cast run the same conversion function.
verified unsigned unwrapped(Wrapped w)
    ensures (result == w.value)
{
    return w;
}

verified unsigned incremented(Wrapped w)
    expects (w.value < 100u)
    ensures (result == w.value + 1u)
{
    return static_cast<unsigned>(w) + 1u;
}

verified unsigned long long widened(Wrapped w)
    ensures (result == w.value)
{
    return unsigned(w);
}

// An explicit conversion to `bool` is run by a condition and by a cast.
struct Flag {
    unsigned bits;

    explicit verified operator bool() const
        ensures (result == (bits != 0u))
    {
        return bits != 0u;
    }
};

verified unsigned flagged(Flag f)
    ensures (result <= 1u)
{
    if (f) {
        return 1u;
    }
    return 0u;
}

verified bool truth(Flag f)
    ensures (result == (f.bits != 0u))
{
    return static_cast<bool>(f);
}

enum class Color : unsigned { red, green };

struct Light {
    unsigned on;

    verified operator Color() const
        ensures (result == (on != 0u ? Color::green : Color::red))
    {
        return on != 0u ? Color::green : Color::red;
    }
};

verified Color shade(Light l)
    ensures (result == (l.on != 0u ? Color::green : Color::red))
{
    return l;
}

// A conversion function that writes its object, run by an initializer.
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
};

verified unsigned read_twice(unsigned x)
    ensures (result == 2u)
{
    Counted c{x, 0u};
    const unsigned first = c;
    const unsigned second = c;
    return c.reads;
}

// Each conversion in a loop writes the object again, so the loop carries a new
// version of what it writes from one iteration to the next.
verified unsigned read_in_loop(unsigned n)
    expects (n < 50u)
    ensures (result == n)
{
    Counted c{1u, 0u};
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n && c.reads == i)
        decreases (n - i)
    {
        const unsigned v = c;
        i = i + 1u;
    }
    return c.reads;
}

int main() {
    const Progression p{1u, 2u};
    std::printf("%u %u %u\n", fourth(p), second(Holder{0u, Progression{3u, 4u}}), p.third());
    const Adder a{5u};
    std::printf("%u %u %u\n", add_one(a, 2u), add_both(a, 2u), tallied(3u, 4u));
    const Wrapped w{6u};
    std::printf("%u %u %llu %u %u\n", unwrapped(w), incremented(w), widened(w), read_twice(9u), read_in_loop(4u));
    std::printf("%u %u %d %d %u %u\n", flagged(Flag{4u}), flagged(Flag{0u}), truth(Flag{4u}) ? 1 : 0,
                truth(Flag{0u}) ? 1 : 0, static_cast<unsigned>(shade(Light{1u})),
                static_cast<unsigned>(shade(Light{0u})));
    return 0;
}
