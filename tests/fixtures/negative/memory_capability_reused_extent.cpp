// SPEC: VERIFIED-038
// A place one access formed within its capability's extent is reached again
// under another capability, whose own extent does not reach it.
verified unsigned read_then_write(unsigned* p)
    expects (readable(p, 5u) && writable(p, 1u))
    ensures (true)
{
    const unsigned held = p[3];
    p[3] = 1u;
    return held;
}

verified unsigned write_then_read(unsigned* p, unsigned i)
    expects (readable(p, 1u) && writable(p, 5u) && i < 5u)
    ensures (true)
{
    p[i] = 1u;
    return p[i];
}

verified unsigned first_then_write(unsigned* p, unsigned n)
    expects (readable(p) && writable(p, n))
    ensures (true)
{
    const unsigned held = *p;
    *p = 1u;
    return held;
}

int main() {
    return 0;
}
