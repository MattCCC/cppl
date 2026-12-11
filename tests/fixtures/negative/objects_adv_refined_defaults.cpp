// SPEC: REFINEOBL-002, REFINEOBL-007, REFINE-055
// A refined record's own default member initializers are a value its
// refinement is owed of wherever they run: a value-initialized local, and a
// member a braced list gives empty braces or leaves out. A member function
// whose reference parameter may be a member of its own object owes the
// object's refinement of what a write through the reference may leave, and its
// caller owes it again of what the call may leave. Each is refused; the
// accepted twin is `fixtures/objects_adversarial.cpp`.
struct Wrong {
    unsigned a = 5u;
    unsigned b = 0u;
};

type WrongOrdered = Wrong where (self.a <= self.b);

struct Nested {
    WrongOrdered w;
    unsigned c;
};

verified unsigned wrong_gap(WrongOrdered o)
    ensures (result <= o.b)
{
    return o.b - o.a;
}

verified unsigned value_initialized()
    ensures (result == 0u)
{
    WrongOrdered w{};
    return wrong_gap(w);
}

verified unsigned left_empty()
    ensures (result == 0u)
{
    Nested n{{}, 1u};
    return wrong_gap(n.w);
}

verified unsigned left_out()
    ensures (result == 0u)
{
    Nested n{};
    return wrong_gap(n.w);
}

struct Pair {
    unsigned a;
    unsigned b;
};

type Ordered = Pair where (self.a <= self.b);

struct Holder {
    Ordered p;
    unsigned c;

    verified void set(unsigned& v)
        expects (p.b < 100u)
        ensures (p.a == 0u && v == 100u && p.b == old(p.b))
    {
        p.a = 0u;
        v = 100u;
    }

    verified unsigned gap() const
        ensures (result <= p.b)
    {
        return p.b - p.a;
    }
};

verified unsigned self_alias(unsigned x)
    expects (x < 50u)
    ensures (result <= x)
{
    Holder h{{x, x}, 0u};
    h.set(h.p.a);
    return h.gap();
}

int main() {
    return 0;
}
