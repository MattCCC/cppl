// SPEC: CLASS-003, CLASS-012, CONSTRUCT-056
// Claims through explicit object parameters, static members and trailing
// return types one step past what they give, attacked (SPEC.md CLASS-003,
// CLASS-012, CONSTRUCT-056). A by-value `this Counter self` written inside is
// claimed to drain the caller's object, directly and through a pointer; a
// reference object and an implicit one are claimed to leave another reference
// that may be the same object, and a caller absorbing its own object to keep
// its count; two calls through `this Counter&` are claimed to add one, and a
// `const` copy to read the count before a write; a refined member of the copy
// is stored 0; an unsafe block writes through a `const` explicit object, a
// `const` implicit one and a static operator's `const` reference; a static
// member through a member of a local is claimed one more than it returns; and
// trailing return types are claimed to bound what they do not: a refinement
// the value need not satisfy, `unsigned char` narrowing a 16-bit value, `int`
// bounding a promoted sum at 65535, and a static member's sum one past it. Each
// claim is false at some input and must be refused. The true counterparts are
// in `member_forms_adversarial.cpp`.

type Positive = unsigned where (self > 0u);
type Small = unsigned where (self <= 100u);

struct Counter {
    unsigned count;

    verified unsigned drain(this Counter self)
        ensures (result == 0u)
    {
        self.count = 0u;
        return self.count;
    }

    verified void set(this Counter& self, unsigned value)
        ensures (self.count == value)
    {
        self.count = value;
    }

    verified void bump(this Counter& self)
        expects (self.count < 100u)
        ensures (self.count == old(self.count) + 1u)
    {
        self.count = self.count + 1u;
    }

    verified void absorb(this Counter& self, const Counter& other)
        expects (self.count < 100u)
        ensures (other.count == old(other.count) && self.count == old(self.count) + 1u)
    {
        self.count = self.count + 1u;
    }

    verified void absorb_implicit(const Counter& other)
        expects (count < 100u)
        ensures (other.count == old(other.count) && count == old(count) + 1u)
    {
        count = count + 1u;
    }

    verified unsigned peek(this const Counter self)
        ensures (result == self.count)
    {
        return self.count;
    }

    verified unsigned look(this const Counter& self)
        ensures (result == 1u)
    {
        unsafe {
            const_cast<Counter&>(self).count = 0u;
        }
        return 1u;
    }

    verified unsigned look_implicit() const
        ensures (result == 1u)
    {
        unsafe {
            const_cast<Counter*>(this)->count = 0u;
        }
        return 1u;
    }

    static verified unsigned operator()(const unsigned& r)
        ensures (result == 1u)
    {
        unsafe {
            const_cast<unsigned&>(r) = 0u;
        }
        return 1u;
    }

    static verified unsigned scale(unsigned x)
        expects (x < 1000u)
        ensures (result == x * 3u)
    {
        return x * 3u;
    }
};

struct Holder {
    Positive p;

    verified unsigned leak(this Holder self)
        ensures (result > 0u)
    {
        self.p = 0u;
        return self.p;
    }
};

struct Nest {
    Counter inner;
    unsigned other;
};

struct Box {
    unsigned short v;

    verified auto small() const -> Small
        ensures (true)
    {
        return v;
    }

    verified auto narrow() const -> unsigned char
        ensures (result == v)
    {
        return static_cast<unsigned char>(v);
    }

    verified auto sum(unsigned short w) const noexcept -> int
        ensures (result <= 65535)
    {
        return v + w;
    }

    static verified auto twice(unsigned x) -> unsigned
        ensures (result == x + x + 1u)
    {
        return x + x;
    }
};

verified unsigned drained_wrong(unsigned v)
    ensures (result == 0u)
{
    Counter c{v};
    const unsigned r = c.drain();
    return c.count + r;
}

verified unsigned through_pointer(Counter* p, unsigned v)
    expects (readable(p) && writable(p))
    ensures (result == 0u)
{
    p->set(v);
    const unsigned r = p->drain();
    return p->count + r;
}

verified unsigned self_absorb(unsigned v)
    expects (v < 50u)
    ensures (result == v)
{
    Counter c{v};
    c.absorb(c);
    return c.count;
}

verified unsigned self_absorb_implicit(unsigned v)
    expects (v < 50u)
    ensures (result == v)
{
    Counter c{v};
    c.absorb_implicit(c);
    return c.count;
}

verified unsigned bumped(unsigned v)
    expects (v < 50u)
    ensures (result == v + 1u)
{
    Counter c{v};
    c.bump();
    c.bump();
    return c.count;
}

verified unsigned peeked(unsigned v)
    expects (v < 50u)
    ensures (result == v)
{
    Counter c{v};
    c.bump();
    return c.peek();
}

verified unsigned looked(unsigned v)
    ensures (result == v + 1u || v == 4294967295u)
{
    Counter c{v};
    const unsigned r = c.look();
    return c.count + r;
}

verified unsigned looked_implicit(unsigned v)
    ensures (result == v + 1u || v == 4294967295u)
{
    Counter c{v};
    const unsigned r = c.look_implicit();
    return c.count + r;
}

verified unsigned operated(Counter op, unsigned v)
    ensures (result == v + 1u || v == 4294967295u)
{
    unsigned w = v;
    const unsigned r = op(w);
    return w + r;
}

verified unsigned member_static(unsigned x)
    expects (x < 100u)
    ensures (result == x * 3u + 1u)
{
    Nest n{{0u}, 0u};
    return n.inner.scale(x);
}
