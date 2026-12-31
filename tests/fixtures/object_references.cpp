// SPEC: 12.9, 12.10, CONSTRUCT-015, CLASS-008, COVERAGE-053
// A reference local to an object of class or array type is another name for the
// object it is bound to: a write through either is read through both, and the
// members no write names keep their values. The object may be a local, a
// parameter, the implicit object, or a member or an element of one at a
// constant position. A reference bound to a temporary names an object of its
// own. Every claim here is proven; `negative/object_references_claims.cpp`
// claims a value from before a write or of a sibling, and
// `negative/object_references.sh` refuses it.

#include <array>
#include <cstdio>
#include <utility>

struct Pair {
    unsigned a;
    unsigned b;

    verified unsigned first() const
        ensures (result == a)
    {
        return a;
    }

    verified void set(unsigned value)
        ensures (a == value && b == old(b))
    {
        a = value;
    }
};

struct Outer {
    Pair left;
    Pair right;
    unsigned items[3];
};

verified unsigned through_name(unsigned v)
    ensures (result == v)
{
    Outer outer{{1u, 2u}, {3u, 4u}, {5u, 6u, 7u}};
    Pair& pair = outer.left;
    pair.a = v;
    return outer.left.a;
}

verified unsigned through_object(unsigned v)
    ensures (result == v)
{
    Outer outer{{1u, 2u}, {3u, 4u}, {5u, 6u, 7u}};
    Pair& pair = outer.left;
    outer.left.a = v;
    return pair.a;
}

// The member beside the one the reference names keeps its value.
verified unsigned sibling(unsigned v)
    ensures (result == 3u)
{
    Outer outer{{1u, 2u}, {3u, 4u}, {5u, 6u, 7u}};
    Pair& pair = outer.left;
    pair.a = v;
    pair.b = v;
    return outer.right.a;
}

verified unsigned read_member(const Outer& outer)
    ensures (result == outer.right.b)
{
    const Pair& pair = outer.right;
    return pair.b;
}

verified void write_member(Outer& outer, unsigned v)
    ensures (outer.left.a == v && outer.left.b == old(outer.left.b) && outer.right.a == old(outer.right.a))
{
    Pair& pair = outer.left;
    pair.a = v;
}

// A parameter passed by value is the function's own object.
verified unsigned own_parameter(Outer outer, unsigned v)
    ensures (result == v)
{
    Outer& same = outer;
    same.right.b = v;
    return outer.right.b;
}

// One the body never writes is read whole, through the reference, as it was
// passed.
verified unsigned unwritten_parameter(Pair pair)
    ensures (result == pair.a)
{
    const Pair& same = pair;
    Pair copy = same;
    return copy.a;
}

// A reference to a reference's object, and one to a member of it.
verified unsigned chained(unsigned v)
    ensures (result == v)
{
    Outer outer{{1u, 2u}, {3u, 4u}, {5u, 6u, 7u}};
    Outer& whole = outer;
    Pair& pair = whole.right;
    unsigned& member = pair.b;
    member = v;
    return outer.right.b;
}

// `T& r{o}` and `T&& r = std::move(o)` name `o` itself.
verified unsigned listed_and_moved(unsigned v)
    ensures (result == v)
{
    Pair pair{1u, 2u};
    Pair& listed{pair};
    Pair&& moved = std::move(pair);
    listed.a = v;
    return moved.a;
}

// Calls on the object and calls handed it.
verified void store(Pair& pair, unsigned v)
    ensures (pair.b == v && pair.a == old(pair.a))
{
    pair.b = v;
}

verified unsigned called(unsigned v)
    expects (v < 100u)
    ensures (result == v + v)
{
    Outer outer{{1u, 2u}, {3u, 4u}, {5u, 6u, 7u}};
    Pair& pair = outer.right;
    pair.set(v);
    store(pair, v);
    return outer.right.first() + pair.b;
}

// The object whole: copied from and assigned through the reference.
verified unsigned copied(unsigned v)
    ensures (result == v)
{
    Outer outer{{v, 2u}, {3u, 4u}, {5u, 6u, 7u}};
    const Pair& left = outer.left;
    Pair& right = outer.right;
    const Pair copy = left;
    right = copy;
    return outer.right.a;
}

verified unsigned in_loop(unsigned n)
    expects (n < 100u)
    ensures (result == n)
{
    Outer outer{{0u, 2u}, {3u, 4u}, {5u, 6u, 7u}};
    Pair& pair = outer.left;
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n && outer.left.a == i && pair.a == i)
        decreases (n - i)
    {
        Pair& inside = outer.left;
        unsigned& member = inside.a;
        member = i + 1u;
        i = i + 1u;
    }
    return pair.a;
}

// Arrays, at a constant position and at a term.
verified unsigned element(unsigned v)
    ensures (result == v)
{
    Pair pairs[2] = {{1u, 2u}, {3u, 4u}};
    Pair& second = pairs[1];
    second.a = v;
    return pairs[1].a;
}

verified unsigned array_member(unsigned i, unsigned v)
    expects (i < 3u)
    ensures (result == v)
{
    Outer outer{{1u, 2u}, {3u, 4u}, {5u, 6u, 7u}};
    unsigned (&items)[3] = outer.items;
    items[i] = v;
    return outer.items[i];
}

verified unsigned standard_array(unsigned v)
    ensures (result == v)
{
    std::array<unsigned, 2> values{1u, 2u};
    std::array<unsigned, 2>& same = values;
    same[1] = v;
    return values[1];
}

// A reference bound to a temporary names an object of its own.
verified Pair made(unsigned v)
    ensures (result.a == v && result.b == 1u)
{
    return Pair{v, 1u};
}

verified unsigned from_call(unsigned v)
    ensures (result == v)
{
    const Pair& pair = made(v);
    return pair.a;
}

verified unsigned from_list(unsigned v)
    ensures (result == v)
{
    const Pair& pair = {v, 2u};
    return pair.a;
}

verified unsigned own_temporary(unsigned v)
    ensures (result == v)
{
    Pair&& pair = Pair{1u, 2u};
    pair.b = v;
    return pair.b;
}

verified unsigned copied_temporary(unsigned v)
    ensures (result == v)
{
    Pair source{v, 2u};
    const Pair& copy = Pair(source);
    source.a = 9u;
    return copy.a;
}

// Names of its members, and a lambda that captures it by reference.
verified unsigned decomposed(unsigned v)
    ensures (result == v)
{
    Pair source{1u, 2u};
    Pair& pair = source;
    auto& [first, second] = pair;
    second = v;
    return source.b;
}

verified unsigned captured(unsigned v)
    ensures (result == v)
{
    Pair source{1u, 2u};
    Pair& pair = source;
    const auto write = [&pair, v]() {
        pair.a = v;
    };
    write();
    return source.a;
}

// The implicit object, whole and by a member.
struct Meter {
    unsigned count;
    Pair held;

    verified void reset(unsigned v)
        ensures (count == v && held.a == v && held.b == old(held.b))
    {
        Meter& self = *this;
        self.count = v;
        Pair& pair = held;
        pair.a = v;
    }

    verified unsigned level() const
        ensures (result == count)
    {
        const Meter& self = *this;
        return self.count;
    }
};

// A reference to an object whose destructor the program provides: naming it
// destroys nothing, and the object is destroyed once where its block ends.
struct Guard {
    unsigned held;

    verified ~Guard()
        expects (held == 0u)
        ensures (old(held) == 0u)
    {}
};

verified unsigned guarded(unsigned v)
    ensures (result == v)
{
    unsigned seen = 0u;
    {
        Guard guard{v};
        Guard& same = guard;
        seen = same.held;
        same.held = 0u;
    }
    return seen;
}

// A reference at the object's own refined type: the object owes the refinement
// at each write through either name.
type Ordered = Pair where (self.a <= self.b);

verified unsigned refined(unsigned v)
    expects (v < 100u)
    ensures (result == v + 1u)
{
    Ordered pair{v, v};
    Ordered& same = pair;
    same.b = v + 1u;
    return pair.b;
}

// A constructor's body gives a member its value through a reference to it.
struct Twice {
    unsigned a;
    unsigned b;

    verified Twice(unsigned v)
        ensures (a == v && b == v)
        : a(v)
    {
        unsigned& other = b;
        other = v;
    }
};

verified unsigned constructed(unsigned v)
    ensures (result == v)
{
    const Twice twice(v);
    const Twice& same = twice;
    return same.b;
}

int main() {
    std::printf("%u %u %u\n", through_name(8u), through_object(9u), sibling(10u));
    Outer outer{{1u, 2u}, {3u, 4u}, {5u, 6u, 7u}};
    write_member(outer, 11u);
    std::printf("%u %u %u %u\n", read_member(outer), outer.left.a, outer.left.b, own_parameter(outer, 12u));
    std::printf("%u %u %u %u\n", chained(13u), listed_and_moved(14u), called(15u), copied(16u));
    std::printf("%u %u %u %u\n", in_loop(17u), element(18u), array_member(2u, 19u), standard_array(20u));
    std::printf("%u %u %u %u\n", from_call(21u), from_list(22u), own_temporary(23u), copied_temporary(24u));
    std::printf("%u %u\n", decomposed(25u), captured(26u));
    Meter meter{1u, {2u, 3u}};
    meter.reset(27u);
    std::printf("%u %u %u %u %u\n", meter.level(), meter.held.a, meter.held.b, guarded(28u), refined(29u));
    std::printf("%u %u\n", constructed(31u), unwritten_parameter(Pair{32u, 2u}));
    return 0;
}
