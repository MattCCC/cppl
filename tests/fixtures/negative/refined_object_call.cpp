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

    verified void lift()
        expects (lo < 1000u)
        ensures (lo == old(lo) + 1u && hi == old(hi))
    {
        ++lo;
    }
};

type Span = Box where (self.lo <= self.hi);

verified void bump(unsigned& v)
    expects (v < 1000u)
    ensures (v == old(v) + 1u)
{
    ++v;
}

verified Pair make(unsigned x)
    expects (x < 100u)
    ensures (result.a == x + 3u && result.b == x)
{
    return Pair{x + 3u, x};
}

verified unsigned called(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    Ordered o{x, x};
    bump(o.a);
    o.a = x;
    return o.b;
}

verified unsigned whole(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    Ordered o{x, x};
    o = make(x);
    o.a = x;
    return o.b;
}

verified unsigned member_function(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    Span s{x, x};
    s.lift();
    return s.lo;
}

verified unsigned member_whole(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    Holder h{{x, x}, 0u};
    h.p = Pair{x + 1u, x};
    return h.p.b;
}

verified unsigned member_initialized(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    Holder h{{x + 1u, x}, 0u};
    return h.p.b;
}

verified unsigned unsafe_block(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    Ordered o{x, x};
    unsafe {
        o.b = x + 1u;
    }
    o.b = x;
    return o.a;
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

verified unsigned indeterminate(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    Ordered o;
    o.a = x;
    o.b = x;
    return o.b;
}

verified unsigned call_assigned(unsigned x)
    expects (x < 100u)
    ensures (result == x + x + 2u)
{
    Ordered o{x, x};
    o.b = take(o.a);
    return o.a + o.b;
}

verified unsigned call_whole(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    Ordered o{x, x};
    o = touch(o.a);
    return o.b;
}

verified unsigned call_returned(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    Ordered o{x, x};
    return take(o.a);
}

verified unsigned call_discarded(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    Ordered o{x, x};
    if ((bump(o.a), o.a = x) == x) {
        return o.b;
    }
    return x;
}

int main() {
    return 0;
}
