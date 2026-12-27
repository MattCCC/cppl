// SPEC: VERIFIED-037, VERIFIED-038, VERIFIED-046, DEFINEDBEHAVIOR-008
verified unsigned fetch(const unsigned* p)
    expects (readable(p))
    ensures (true)
{
    return *p;
}

verified unsigned fetch_first(const unsigned* p, unsigned n)
    expects (readable(p, n))
    expects (n > 0u)
    ensures (true)
{
    return p[0u];
}

verified unsigned guarded(const unsigned* p)
    expects (p == nullptr || readable(p))
    ensures (true)
{
    if (p == nullptr)
        return 0u;
    return *p;
}

verified unsigned from_local(unsigned input)
    ensures (true)
{
    const unsigned x = input;
    return fetch(&x);
}

verified unsigned from_extent()
    ensures (true)
{
    const unsigned x = 2u;
    return fetch_first(&(x), 1u);
}

verified unsigned from_nullable()
    ensures (true)
{
    const unsigned x = 3u;
    return guarded(&x);
}

int main() {
    return from_local(6u) == 6u && from_extent() == 2u && from_nullable() == 3u ? 0 : 1;
}
