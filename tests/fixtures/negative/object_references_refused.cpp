// Every way a reference local to an object is bound that this implementation
// does not follow, one function each, refused by name (SPEC.md 12.9): an object
// chosen by a condition; a pointee in a refined object or without a capability;
// a base subobject; storage the function does not own; a refinement only the
// reference states; the reference itself; a copy of the object a lambda
// captures; a write through one name unsequenced with a read through the other;
// and a position the array has no element at.

#include <cstdio>

struct Pair {
    unsigned a;
    unsigned b;
};

type Ordered = Pair where (self.a <= self.b);

struct Wide : Pair {
    unsigned c;
};

Pair configured{1u, 2u};

verified unsigned chosen(bool first)
    ensures (result >= 1u)
{
    Pair left{1u, 2u};
    Pair right{3u, 4u};
    Pair& pair = first ? left : right;
    return pair.a;
}

verified unsigned refined_pointee(Ordered* p)
    expects (readable(p) && writable(p))
    ensures (result == 5u)
{
    Pair& pair = *p;
    pair.a = 5u;
    return pair.a;
}

verified unsigned pointed(const Pair* p)
    expects (p != nullptr)
    ensures (result == result)
{
    const Pair& pair = *p;
    return pair.a;
}

verified unsigned base_part(unsigned v)
    ensures (result == v)
{
    Wide wide{{v, 2u}, 3u};
    Pair& pair = wide;
    return pair.a;
}

verified unsigned shared_object()
    ensures (result >= 0u)
{
    const Pair& pair = configured;
    return pair.a;
}

verified unsigned refined_name(unsigned v)
    expects (v < 9u)
    ensures (result == v)
{
    Pair source{v, 9u};
    Ordered& ordered = source;
    source.b = 0u;
    return ordered.a;
}

verified unsigned own_name()
    ensures (result == result)
{
    Pair& pair = pair;
    return pair.a;
}

verified unsigned copied_capture(unsigned v)
    ensures (result == v)
{
    Pair source{1u, 2u};
    Pair& pair = source;
    const auto read = [pair]() {
        return pair.a;
    };
    source.a = v;
    return read();
}

verified unsigned unsequenced(unsigned v)
    expects (v < 9u)
    ensures (result == v + v)
{
    Pair source{1u, 2u};
    Pair& pair = source;
    return source.a + (pair.a = v);
}

struct Table {
    unsigned cells[2][3];
};

verified unsigned past_the_end(const Pair (&pairs)[2])
    ensures (result == 7u)
{
    [[maybe_unused]] const Pair& pair = pairs[2];
    return 7u;
}

verified unsigned past_the_row(const Table& table)
    ensures (result == 7u)
{
    [[maybe_unused]] const unsigned(&row)[3] = table.cells[2];
    return 7u;
}

int main() {
    std::printf("%u\n", chosen(true));
    return 0;
}
