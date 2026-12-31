// What a reference to an object cannot hide (SPEC.md 12.9, 12.10, I.6,
// UNSAFE-003): a write through either name reaches the object both name, a
// member no write names keeps its value, a reference is never bound again, and
// a temporary it is bound to is an object of its own. Each claim below is the
// value a body that lost that would have, and each is refused.

#include <cstdio>

struct Pair {
    unsigned a;
    unsigned b;
};

type Ordered = Pair where (self.a <= self.b);

struct Outer {
    Pair left;
    Pair right;
    unsigned items[3];
};

verified unsigned stale_object(unsigned v)
    expects (v > 1u)
    ensures (result == 1u)
{
    Outer outer{{1u, 2u}, {3u, 4u}, {5u, 6u, 7u}};
    Pair& pair = outer.left;
    pair.a = v;
    return outer.left.a;
}

verified unsigned stale_reference(unsigned v)
    expects (v > 1u)
    ensures (result == 1u)
{
    Outer outer{{1u, 2u}, {3u, 4u}, {5u, 6u, 7u}};
    const Pair& pair = outer.left;
    outer.left.a = v;
    return pair.a;
}

verified unsigned wrong_sibling(unsigned v)
    expects (v > 3u)
    ensures (result == v)
{
    Outer outer{{1u, 2u}, {3u, 4u}, {5u, 6u, 7u}};
    Pair& pair = outer.left;
    pair.a = v;
    return outer.right.a;
}

// An assignment writes the object the reference names; it binds nothing.
verified unsigned bound_again(unsigned v)
    expects (v > 3u)
    ensures (result == v)
{
    Pair first{1u, 2u};
    Pair second{3u, 4u};
    Pair& pair = first;
    pair = second;
    second.a = v;
    return pair.a;
}

verified unsigned unbound_assignment(unsigned v)
    expects (v > 3u)
    ensures (result == 1u)
{
    Pair first{1u, 2u};
    const Pair second{v, 4u};
    Pair& pair = first;
    pair = second;
    return first.a;
}

verified unsigned stale_element(unsigned i, unsigned v)
    expects (i < 3u && v > 7u)
    ensures (result == 5u)
{
    Outer outer{{1u, 2u}, {3u, 4u}, {5u, 6u, 7u}};
    unsigned(&items)[3] = outer.items;
    items[i] = v;
    return outer.items[0];
}

// The temporary is a copy, which a write to its source does not reach.
verified unsigned live_copy(unsigned v)
    expects (v > 3u)
    ensures (result == v)
{
    Pair source{1u, 2u};
    const Pair& copy = Pair(source);
    source.a = v;
    return copy.a;
}

// A write inside a loop, through a name the loop declares.
verified unsigned in_loop(unsigned n)
    ensures (result == 0u)
{
    Pair source{0u, 2u};
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n && source.a == 0u)
        decreases (n - i)
    {
        Pair& pair = source;
        pair.a = 1u;
        i = i + 1u;
    }
    return source.a;
}

// An unsafe block that names only the reference may write the object.
verified unsigned unsafe_write(unsigned v)
    ensures (result == v)
{
    Pair source{v, 2u};
    Pair& pair = source;
    unsafe {
        pair.a = 3u;
    }
    return source.a;
}

verified unsigned captured(unsigned v)
    expects (v > 1u)
    ensures (result == 1u)
{
    Pair source{1u, 2u};
    Pair& pair = source;
    const auto write = [&pair, v]() {
        pair.a = v;
    };
    write();
    return source.a;
}

struct Meter {
    unsigned count;

    verified void reset()
        ensures (count == old(count))
    {
        Meter& self = *this;
        self.count = 0u;
    }
};

// The object's refinement is owed at a write through a name that states none,
// and of the temporary a reference at that type is bound to.
verified unsigned out_of_order(unsigned v)
    expects (v < 9u)
    ensures (result == v)
{
    Ordered ordered{9u, 9u};
    Pair& pair = ordered;
    pair.b = v;
    return ordered.b;
}

verified unsigned disordered_temporary(unsigned v)
    expects (v < 9u)
    ensures (result == v)
{
    const Ordered& ordered = Pair{9u, v};
    return ordered.b;
}

verified unsigned out_of_order_pointee(Ordered* p)
    expects (readable(p) && writable(p))
    ensures (result == 5u)
{
    Pair& pair = *p;
    pair.a = 5u;
    return pair.a;
}

// A parameter the body never writes, read whole through a reference to it, is
// the object as passed, not another member of it.
verified unsigned other_member(Pair pair)
    ensures (result == pair.b)
{
    const Pair& same = pair;
    Pair copy = same;
    return copy.a;
}

int main() {
    std::printf("%u\n", stale_object(2u));
    return 0;
}
