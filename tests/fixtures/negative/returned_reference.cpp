// SPEC: CONTRACTCOMP-012, EDGECASE-005, STORAGE-003
verified static const unsigned& checked(const unsigned& x)
    expects (x < 10u)
    ensures (result == x)
{
    return x;
}

verified unsigned stale()
    ensures (result == 1u)
{
    unsigned x = 1u;
    const unsigned& r = checked(x);
    x = 4u;
    return r;
}

verified unsigned missed()
    ensures (result == 12u)
{
    unsigned x = 12u;
    const unsigned& r = checked(x);
    return r;
}

verified unsigned temporary()
    ensures (result == 5u)
{
    const unsigned& r = checked(5u);
    return r;
}

verified unsigned converted()
    ensures (result == 5u)
{
    unsigned short x = 5u;
    const unsigned& r = checked(x);
    return r;
}

verified unsigned uninitialized()
    ensures (result == 1u)
{
    unsigned x;
    const unsigned& r = checked(x);
    x = 1u;
    return r;
}

verified const unsigned& expires(unsigned x)
    ensures (result == x)
{
    return x;
}

verified const unsigned& local(const unsigned& x)
    ensures (result == x)
{
    const unsigned y = x;
    return y;
}

verified const unsigned& converted_return(const unsigned short& x)
    ensures (result == x)
{
    return x;
}

verified const unsigned& materialized(const unsigned& x)
    ensures (result == x)
{
    return x + 0u;
}

verified const unsigned& unrelated(const unsigned& x)
    ensures (result == x)
{
    static const unsigned other = 1u;
    return other;
}

constexpr unsigned other = 7u;
verified const unsigned& mismatched(const unsigned& x)
    ensures (result == 7u)
{
    return other;
}

verified const unsigned& exported(const unsigned& x)
    ensures (result == x)
{
    return x;
}

verified unsigned retained()
    ensures (result == 1u)
{
    unsigned x = 1u;
    const unsigned& r = exported(x);
    return r;
}

int main() { return 0; }
