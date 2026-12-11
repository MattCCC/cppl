// A braced list handed to a call initializes the parameter's members in
// declaration order, a member it leaves out from its default member
// initializer, and its elements in order: a claim that reads them otherwise
// is false.

struct Pair {
    unsigned a;
    unsigned b;
};

struct Defaults {
    unsigned a;
    unsigned b = 7u;
    unsigned c;
};

verified unsigned first(Pair p)
    ensures (result == p.a)
{
    return p.a;
}

verified unsigned middle(const Defaults& d)
    ensures (result == d.b)
{
    return d.b;
}

verified unsigned next_index(unsigned& i)
    expects (i < 2u)
    ensures (i == old(i) + 1u && result == old(i))
{
    const unsigned was = i;
    ++i;
    return was;
}

verified unsigned swapped(unsigned x)
    expects (x < 100u)
    ensures (result == 1u)
{
    return first({x, 1u});
}

verified unsigned zeroed(unsigned x)
    expects (x < 100u)
    ensures (result == 0u)
{
    return middle({.a = x, .c = 2u});
}

verified unsigned read_late(unsigned x)
    expects (x < 100u)
    ensures (result == 1u)
{
    unsigned i = 0u;
    return first({i, next_index(i)});
}

int main() {
    return static_cast<int>(swapped(4u) + zeroed(4u) + read_late(4u));
}
