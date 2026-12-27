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

verified unsigned too_many()
    ensures (true)
{
    const unsigned x = 6u;
    return fetch_first(&x, 2u);
}

verified unsigned unrelated(const unsigned* other)
    ensures (true)
{
    const unsigned x = 6u;
    fetch(&x);
    return fetch(other);
}

verified unsigned null_value()
    ensures (true)
{
    return fetch(nullptr);
}

verified unsigned not_initialized()
    ensures (true)
{
    unsigned x;
    return fetch(&x);
}

verified unsigned not_local(const unsigned& x)
    ensures (true)
{
    return fetch(&x);
}

verified unsigned wrong_return()
    ensures (result == 7u)
{
    const unsigned x = 6u;
    return fetch(&x);
}

int main() { return 0; }
