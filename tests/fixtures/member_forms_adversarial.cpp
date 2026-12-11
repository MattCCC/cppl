// Explicit object parameters, static operators, static members called through
// an object and trailing return types, attacked from the accepted side
// (SPEC.md CLASS-003, CLASS-012, CONSTRUCT-056, CONSTRUCT-061). The true
// counterpart of each claim in `negative/member_forms_adv_*.cpp`: a by-value
// `this Counter self` written inside leaves the caller's object, and a by-value
// call operator likewise; a by-value object writes a reference to the caller's
// own object; two calls through `this Counter&` each add one; a `const` copy
// reads the count after a write; an unsafe block writes only the copy; a
// refined member of the copy is stored a value of its refinement; static
// `operator()` and `operator[]` are called on a temporary, a parameter and by
// name, and a static member through a member of a local and a reference
// parameter; trailing return types state a refinement owed of the value, a
// narrower type the value fits and `int` the promoted sum fits. Each is proven
// with nothing unresolved, and the program checks each claim against what it
// computes. `tests/e2e/member_forms_adversarial.sh` drives it.
#include <cstdio>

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
        ensures (self.count == old(self.count) + 1u)
    {
        self.count = self.count + 1u;
    }

    verified unsigned peek(this const Counter self)
        ensures (result == self.count)
    {
        return self.count;
    }

    verified void copy_into(this Counter self, Counter& out)
        expects (self.count < 100u)
        ensures (out.count == self.count + 1u)
    {
        out.count = self.count + 1u;
    }

    verified unsigned operator()(this Counter self, unsigned x)
        expects (x < 100u && self.count < 100u)
        ensures (result == self.count + x)
    {
        self.count = self.count + x;
        return self.count;
    }

    verified unsigned look_copy(this Counter self)
        ensures (result == 1u)
    {
        unsafe {
            self.count = 0u;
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

    verified unsigned keep(this Holder self)
        ensures (result > 0u)
    {
        self.p = 1u;
        return self.p;
    }
};

struct Nest {
    Counter inner;
    unsigned other;
};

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

struct Box {
    unsigned short v;

    verified auto small() const -> Small
        expects (v <= 100u)
        ensures (true)
    {
        return v;
    }

    verified auto narrow() const -> unsigned char
        expects (v < 256u)
        ensures (result == v)
    {
        return static_cast<unsigned char>(v);
    }

    verified auto sum(unsigned short w) const noexcept -> int
        ensures (result <= 131070)
    {
        return v + w;
    }

    static verified auto twice(unsigned x) -> unsigned
        expects (x < 1000u)
        ensures (result == x + x)
    {
        return x + x;
    }
};

verified unsigned drained_keeps(unsigned v)
    ensures (result == v)
{
    Counter c{v};
    const unsigned r = c.drain();
    return c.count + r;
}

verified unsigned copied_into_self(unsigned v)
    expects (v < 50u)
    ensures (result == v + 1u)
{
    Counter c{v};
    c.copy_into(c);
    return c.count;
}

verified unsigned absorbed(unsigned v, unsigned w)
    expects (v < 50u)
    ensures (result == v + 1u + w)
{
    Counter c{v};
    const Counter d{w};
    c.absorb(d);
    return c.count + d.count;
}

verified unsigned called_by_value(unsigned v)
    expects (v < 50u)
    ensures (result == v + v + 3u)
{
    Counter c{v};
    const unsigned r = c(3u);
    return c.count + r;
}

verified unsigned bumped(unsigned v)
    expects (v < 50u)
    ensures (result == v + 2u)
{
    Counter c{v};
    c.bump();
    c.bump();
    return c.count;
}

verified unsigned peeked(unsigned v)
    expects (v < 50u)
    ensures (result == v + 1u)
{
    Counter c{v};
    c.bump();
    return c.peek();
}

verified unsigned looked_copy(unsigned v)
    ensures (result == v + 1u || v == 4294967295u)
{
    Counter c{v};
    const unsigned r = c.look_copy();
    return c.count + r;
}

verified unsigned temporary_call(unsigned x)
    expects (x < 100u)
    ensures (result == x + x + x + 1u)
{
    return Twice{}(x) + Successor{}[x];
}

verified unsigned parameter_call(Twice t, Successor s, unsigned x)
    expects (x < 100u)
    ensures (result == x + x + x + 1u)
{
    return t(x) + s[x];
}

verified unsigned named_call(unsigned x)
    expects (x < 100u)
    ensures (result == x + x + x + 1u)
{
    return Twice::operator()(x) + Successor::operator[](x);
}

verified unsigned member_static(unsigned x)
    expects (x < 100u)
    ensures (result == x * 3u)
{
    Nest n{{0u}, 0u};
    return n.inner.scale(x);
}

verified unsigned kept(unsigned v)
    expects (v > 0u)
    ensures (result > 0u)
{
    const Holder holder{v};
    return holder.keep();
}

verified unsigned ref_static(Counter& c, unsigned x)
    expects (x < 100u)
    ensures (result == x * 3u && c.count == old(c.count))
{
    return c.scale(x);
}

unsigned failures = 0u;
unsigned long long digest = 0u;

void check(const char* name, long long input, long long value, bool holds) {
    digest = digest * 1000003u + static_cast<unsigned long long>(value);
    if (!holds) {
        std::printf("%s(%lld) returned %lld, against its contract\n", name, input, value);
        ++failures;
    }
}

int main() {
    const unsigned values[] = {0u, 1u, 7u, 49u};
    for (const unsigned v : values) {
        check("drained_keeps", v, drained_keeps(v), drained_keeps(v) == v);
        check("copied_into_self", v, copied_into_self(v), copied_into_self(v) == v + 1u);
        Counter c{v};
        check("absorbed", v, absorbed(v, 5u), absorbed(v, 5u) == v + 6u);
        check("called_by_value", v, called_by_value(v), called_by_value(v) == v + v + 3u);
        check("bumped", v, bumped(v), bumped(v) == v + 2u);
        check("peeked", v, peeked(v), peeked(v) == v + 1u);
        check("looked_copy", v, looked_copy(v), looked_copy(v) == v + 1u);
        check("temporary_call", v, temporary_call(v), temporary_call(v) == 3u * v + 1u);
        check("parameter_call", v, parameter_call(Twice{}, Successor{}, v),
              parameter_call(Twice{}, Successor{}, v) == 3u * v + 1u);
        check("named_call", v, named_call(v), named_call(v) == 3u * v + 1u);
        check("member_static", v, member_static(v), member_static(v) == 3u * v);
        check("ref_static", v, ref_static(c, v), ref_static(c, v) == 3u * v && c.count == v);
        check("kept", v, kept(v + 1u), kept(v + 1u) > 0u);
        const Box box{static_cast<unsigned short>(v)};
        check("Box::small", v, box.small(), box.small() == v);
        check("Box::narrow", v, box.narrow(), box.narrow() == v);
        check("Box::twice", v, Box::twice(v), Box::twice(v) == v + v);
    }
    const Box widest{65535u};
    check("Box::sum", 65535, widest.sum(65535u), widest.sum(65535u) == 131070);
    std::printf("%u failures, digest %llu\n", failures, digest);
    return failures == 0u ? 0 : 1;
}
