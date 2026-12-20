// SPEC: TRUSTED-002, TRUSTED-007, TRUSTED-010, VERIFIED-038, VERIFIED-047
// These assumptions exercise reporting. Their callers here pass live storage.
trusted law source(const unsigned* p, unsigned n)
    expects (n <= 8u)
    proves (readable(p, n));

verified unsigned first(unsigned count, const unsigned* data)
    expects (count > 0u && count <= 8u)
    ensures (result <= 255u)
{
    readable(data, count) by source(data, count);
    return data[count] & 255u;
}

verified unsigned wrapper(const unsigned* data)
    ensures (result <= 255u)
{
    return first(1u, data);
}

trusted law sink(unsigned* q)
    proves (writable(q));

verified void clear(unsigned* p)
    expects (writable(p))
{
    *p = 0u;
}

verified void reset(unsigned* p)
    ensures (true)
{
    writable(p) by sink(p);
    clear(p);
}

int readable(unsigned x) {
    return x == 0u ? 0 : 1;
}

int main() {
    unsigned x = 257;
    if (wrapper(&x) != 1u)
        return 2;
    reset(&x);
    return readable(x);
}
