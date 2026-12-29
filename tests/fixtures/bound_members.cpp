// SPEC: CLASS-044, CLASS-020, EXCEPT-001
// A class that holds nothing but references to integers is a guard: its
// constructor binds each member to a variable of the block that declares the
// local, and its destructor writes that variable where the local's lifetime
// ends, at the end of its block, at a `return` after the returned value is
// taken, and while an exception passes. The destructor's contract speaks of
// the variable through the member, and the declaring body supposes it there.
#include <cstdio>

struct Reset {
    unsigned& place;

    verified explicit Reset(unsigned& p)
        ensures (true)
        : place(p)
    {}

    verified ~Reset()
        ensures (place == 0u)
    {
        place = 0u;
    }

    verified void idle() const
        ensures (true)
    {}
};

// Declared in the class and defined behind it.
struct Raise {
    unsigned& place;

    verified explicit Raise(unsigned& p)
        ensures (true);

    verified ~Raise()
        expects (place < 50u)
        ensures (place == old(place) + 2u);
};

Raise::Raise(unsigned& p) : place(p) {}

Raise::~Raise() {
    place = place + 2u;
}

// Two members may be bound to one object for all the destructor knows, so it
// states what it wrote last.
struct Both {
    unsigned& first;
    bool& second;

    verified Both(unsigned& a, bool& b)
        ensures (true)
        : first(a), second(b)
    {}

    verified ~Both()
        ensures (second)
    {
        first = 1u;
        second = true;
    }
};

verified void may_throw(unsigned n)
    ensures (n <= 3u)
{
    if (n > 3u) {
        throw 1;
    }
}

verified unsigned at_block_end()
    ensures (result == 0u)
{
    unsigned x = 1u;
    {
        const Reset guard(x);
        x = 7u;
    }
    return x;
}

// The value returned is taken before the locals are destroyed.
verified unsigned taken_first()
    ensures (result == 1u)
{
    unsigned x = 1u;
    const Reset guard(x);
    return x;
}

verified unsigned while_unwinding()
    ensures (result == 0u)
{
    unsigned x = 1u;
    try {
        const Reset guard(x);
        throw 5;
    } catch (...) {
    }
    return x;
}

verified unsigned call_throws(unsigned n)
    ensures (result == 0u)
{
    unsigned x = 1u;
    try {
        const Reset guard(x);
        x = 8u;
        may_throw(n);
        x = 9u;
    } catch (...) {
    }
    return x;
}

verified void cleared(unsigned& out, unsigned& other)
    ensures (out == 0u)
{
    const Reset guard(out);
    other = 5u;
    out = 6u;
}

verified void early(unsigned& out, bool leave)
    ensures (out == 0u)
{
    const Reset guard(out);
    if (leave) {
        out = 3u;
        return;
    }
    out = 4u;
}

// The local declared last is destroyed first.
verified unsigned inner_first()
    ensures (result == 0u)
{
    unsigned x = 1u;
    {
        const Reset outer(x);
        const Raise inner(x);
    }
    return x;
}

verified unsigned outer_last()
    ensures (result == 2u)
{
    unsigned x = 1u;
    {
        const Raise outer(x);
        const Reset inner(x);
    }
    return x;
}

verified unsigned twice()
    ensures (result == 5u)
{
    unsigned x = 1u;
    {
        const Raise one(x);
        const Raise two(x);
    }
    return x;
}

verified unsigned through_reference()
    ensures (result == 0u)
{
    unsigned x = 4u;
    unsigned& named = x;
    {
        const Reset guard(named);
    }
    return x;
}

verified unsigned element()
    ensures (result == 2u)
{
    unsigned values[2] = {1u, 2u};
    {
        unsigned& first = values[0];
        const Reset guard(first);
    }
    return values[0] + values[1];
}

// The member of a local names the variable it is bound to.
verified unsigned member_read()
    ensures (result == 1u)
{
    unsigned x = 1u;
    const Reset guard(x);
    return guard.place;
}

verified unsigned member_written()
    ensures (result == 3u)
{
    unsigned x = 1u;
    const Reset guard(x);
    guard.place = 3u;
    guard.idle();
    return x;
}

verified unsigned both()
    ensures (result == 1u)
{
    unsigned count = 5u;
    bool done = false;
    {
        const Both guard(count, done);
    }
    return done ? 1u : 0u;
}

verified unsigned in_handler()
    ensures (result == 0u)
{
    unsigned x = 1u;
    try {
        throw 5;
    } catch (...) {
        const Reset guard(x);
        x = 6u;
    }
    return x;
}

verified unsigned in_branch(bool on)
    ensures (result == (on ? 0u : 1u))
{
    unsigned x = 1u;
    if (on) {
        const Reset guard(x);
    }
    return x;
}

verified unsigned by_value(unsigned n)
    ensures (result == n)
{
    const unsigned kept = n;
    {
        const Reset guard(n);
    }
    return n + kept;
}

int main() {
    unsigned a = 9u;
    unsigned b = 9u;
    cleared(a, b);
    unsigned c = 9u;
    early(c, true);
    unsigned d = 9u;
    early(d, false);
    std::printf("%u %u %u %u %u %u %u %u %u\n", at_block_end(), taken_first(), while_unwinding(), call_throws(2u),
                call_throws(8u), a, b, c, d);
    std::printf("%u %u %u %u %u %u %u %u %u %u %u %u\n", inner_first(), outer_last(), twice(), through_reference(),
                element(), member_read(), member_written(), both(), in_handler(), in_branch(true), in_branch(false),
                by_value(7u));
    return 0;
}
