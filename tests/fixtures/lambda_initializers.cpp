// SPEC: EXPR-029, CONSTRUCT-078, TEMPLATE-001, TEMPLATE-003, VERIFIED-040
verified int invoked_init_capture(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x)
{
    return [n = x]() {
        return n;
    }();
}

verified unsigned snapshot(unsigned& x)
    ensures (x == 8u && result == old(x))
{
    return [n = x, &x]() {
        x = 8u;
        return n;
    }();
}

verified unsigned repeated(unsigned& x)
    ensures (result == old(x) + 2u && x == result)
{
    auto bump = [&r = x]() mutable {
        ++r;
        return r;
    };
    bump();
    return bump();
}

template <typename T>
verified T twice(T value)
    ensures (result == value + value)
{
    T sum = 0;
    auto add = [&sum](auto v) mutable {
        sum += v;
    };
    add(value);
    add(value);
    return sum;
}

verified unsigned immediate_reference(unsigned& x)
    ensures (result == 3u && x == 3u)
{
    return [&r = x](auto v) mutable {
        r = v;
        return r;
    }(3u);
}

verified unsigned counted(unsigned n)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        [&r = i]() mutable {
            ++r;
        }();
    }
    return i;
}

// SPEC: REFINE-010
type Small = unsigned where (self < 4u);

verified unsigned crossing(unsigned n)
    expects (n < 4u)
    ensures (result == n)
{
    Small x = 0u;
    [&r = x](unsigned v) mutable {
        r = v;
    }(n);
    return x;
}

int main() {
    unsigned x = 3u;
    if (invoked_init_capture(42) != 42 || snapshot(x) != 3u || x != 8u)
        return 1;
    if (repeated(x) != 10u || x != 10u || immediate_reference(x) != 3u || x != 3u)
        return 2;
    return twice(~0u) == ~1u && twice(5ull) == 10ull && counted(4u) == 4u && crossing(3u) == 3u ? 0 : 3;
}
