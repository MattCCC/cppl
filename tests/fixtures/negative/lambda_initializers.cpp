// SPEC: EXPR-029, EXPR-002, CONSTRUCT-078, TEMPLATE-003, VERIFIED-040
verified unsigned stale(unsigned& x, const unsigned& alias)
    expects (alias == 0u)
    ensures (result == 0u)
{
    auto set = [&x]() mutable { x = 1u; };
    set();
    return alias;
}

verified unsigned stale_copy(unsigned& x)
    ensures (result == 8u)
{
    return [n = x, &x]() {
        x = 8u;
        return n;
    }();
}

verified unsigned unordered(unsigned x)
    ensures (result == 2u * x)
{
    unsigned i = x;
    return i++ + [v = i]() { return v; }();
}

template <typename T>
verified T shift_once(T x)
    ensures (result == x + 1)
{
    auto bump = [&x](auto v) mutable { x += v; };
    bump(static_cast<T>(1));
    return x;
}

// SPEC: REFINE-010, LOOP-001. A reference inside the closure reaches
// the same refined place and the next loop head sees its writes.
type Small = unsigned where (self < 4u);

verified unsigned crossing(unsigned n)
    ensures (result == n)
{
    Small x = 0u;
    [&r = x](unsigned v) mutable { r = v; }(n);
    return x;
}

verified unsigned carried(unsigned n)
    ensures (result == 0u)
{
    unsigned x = 0u;
    while (n > 0u)
        invariant (x == 0u)
        decreases (n)
    {
        [&r = x]() mutable { r = 1u; }();
        --n;
    }
    return x;
}

int main() {
    return shift_once(1u) == 2u && shift_once(1) == 2 ? 0 : 1;
}
