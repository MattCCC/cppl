struct Pair {
    unsigned a;
    unsigned b;
};

type Ordered = Pair where (self.a <= self.b);

verified unsigned initialized(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    Ordered o{x + 5u, x};
    return o.b;
}

verified unsigned assigned(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    Ordered o{x, x + 1u};
    o.a = x + 5u;
    o.a = x;
    return o.b;
}

verified unsigned compound(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    Ordered o{x, x + 1u};
    o.a += 2u;
    o.a -= 2u;
    return o.b;
}

verified unsigned nested(unsigned x)
    expects (x < 100u)
    ensures (result == x + 5u)
{
    Ordered o{x, x};
    const unsigned y = (o.a = x + 5u);
    o.a = x;
    return y;
}

verified unsigned parameter(Ordered o)
    expects (o.b < 100u)
    ensures (result == o.b)
{
    o.a = o.b + 1u;
    o.a = 0u;
    return o.b;
}

verified unsigned binding(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    Ordered o{x, x + 1u};
    auto& [a, b] = o;
    a = x + 2u;
    a = x;
    return b;
}

verified unsigned copied(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    Ordered o{x, x + 1u};
    auto [a, b] = o;
    a = x + 9u;
    return b;
}

verified unsigned element(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    Ordered held[2] = {{x, x}, {x, x}};
    held[1].a = x + 1u;
    held[1].a = x;
    return held[1].b;
}

verified unsigned looped(unsigned n)
    expects (n < 100u)
    ensures (result == n)
{
    Ordered o{0u, n};
    unsigned i = 0u;
    while (i < 3u)
        invariant (i <= 3u && o.b == n)
        decreases (3u - i)
    {
        o.a = n + 1u;
        o.a = 0u;
        ++i;
    }
    return o.b;
}

verified unsigned comma(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    Ordered o{x, x};
    o.a = x + 5u, o.a = x;
    return o.b;
}

verified unsigned compound_comma(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    Ordered o{x, x};
    o.a += 5u, o.a -= 5u;
    return o.b;
}

verified unsigned returned_update(unsigned x)
    expects (x < 100u)
    ensures (result == x + 5u)
{
    Ordered o{x, x};
    return o.a += 5u;
}

verified unsigned returned_increment(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    Ordered o{x, x};
    return o.a++;
}

int main() {
    return 0;
}
