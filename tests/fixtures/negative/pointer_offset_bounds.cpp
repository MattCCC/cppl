// SPEC: MEM-003, DEFINEDBEHAVIOR-007
#include <cstddef>

verified unsigned offset_end(unsigned* p, std::size_t n)
    expects (readable(p, n))
    ensures (result == result)
{
    return *(n + p);
}

verified void offset_write(unsigned* p, std::size_t n)
    expects (writable(p, n))
{
    *(p + n) = 0u;
}

verified bool offset_alias(unsigned* p, unsigned* q)
    expects (readable(p) && writable(q))
    ensures (result)
{
    const unsigned before = *p;
    *(q + 0) = 0u;
    return *p == before;
}

verified unsigned negative_offset(unsigned* p)
    expects (readable(p, 2u))
    ensures (result == result)
{
    return *(p + -1);
}

verified unsigned redirected(unsigned* p, std::size_t i, unsigned x)
    expects (readable(p, 2u) && writable(p, 2u) && i < 2u)
    ensures (result == x)
{
    unsigned& slot = *(p + i);
    i = 0;
    slot = x;
    return p[i];
}

int main() {
    return 0;
}
