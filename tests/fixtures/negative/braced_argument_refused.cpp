// A braced list handed to a call where this implementation does not form the
// object the parameter is initialized with: a temporary an rvalue reference
// lets the callee write, a list in an arm C++ evaluates only on some paths,
// and a list whose element writes storage the expression reads unsequenced
// with that write.

struct Pair {
    unsigned a;
    unsigned b;
};

verified unsigned sum(Pair p)
    expects (p.a < 1000u && p.b < 1000u)
    ensures (result == p.a + p.b)
{
    return p.a + p.b;
}

verified unsigned take_rvalue(Pair&& p)
    expects (p.a < 1000u && p.b < 1000u)
    ensures (result == p.a + p.b)
{
    return p.a + p.b;
}

verified unsigned next_index(unsigned& i)
    expects (i < 2u)
    ensures (i == old(i) + 1u && result == old(i))
{
    const unsigned was = i;
    ++i;
    return was;
}

verified unsigned rvalue(unsigned x)
    expects (x < 100u)
    ensures (result == x + x)
{
    return take_rvalue({x, x});
}

verified unsigned arm(unsigned x, bool c)
    expects (x < 100u)
    ensures (result == (c ? x + x : 0u))
{
    return c ? sum({x, x}) : 0u;
}

verified unsigned unsequenced(unsigned x)
    expects (x < 100u)
    ensures (result == 1u)
{
    unsigned i = 0u;
    return sum({next_index(i), 0u}) + i;
}

int main() {
    return static_cast<int>(rvalue(1u) + arm(1u, true) + unsequenced(1u));
}
