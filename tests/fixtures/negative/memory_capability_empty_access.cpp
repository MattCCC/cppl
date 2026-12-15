// SPEC: VERIFIED-038
// A counted capability may count no object. Each function reaches the first
// object, with no subscript, under a capability that does not show one is
// there.
struct Cell {
    unsigned held;
    unsigned spare;

    verified unsigned read() const
        ensures (result == held)
    {
        return held;
    }

    verified void write()
        ensures (held == 1u)
    {
        held = 1u;
    }
};

struct Tag {
    verified unsigned constant() const
        ensures (result == 3u)
    {
        return 3u;
    }
};

verified void store(unsigned& target)
    ensures (target == 1u)
{
    target = 1u;
}

verified unsigned load(const unsigned& from)
    ensures (result == from)
{
    return from;
}

verified unsigned reads(const unsigned* p, unsigned n)
    expects (readable(p, n))
    ensures (true)
{
    return *p;
}

verified void writes(unsigned* p, unsigned n)
    expects (writable(p, n))
    ensures (true)
{
    *p = 3u;
}

verified unsigned reads_member(const Cell* p, unsigned n)
    expects (readable(p, n))
    ensures (true)
{
    return p->spare;
}

verified unsigned passes_const(const unsigned* p, unsigned n)
    expects (readable(p, n))
    ensures (true)
{
    return load(*p);
}

verified unsigned copies(const Cell* p, unsigned n)
    expects (readable(p, n))
    ensures (true)
{
    const Cell copy = *p;
    return copy.held;
}

verified void passes(unsigned* p, unsigned n)
    expects (readable(p, n) && writable(p, n))
    ensures (true)
{
    store(*p);
}

verified unsigned receives(const Cell* p, unsigned n)
    expects (readable(p, n))
    ensures (true)
{
    return p->read();
}

verified void receives_written(Cell* p, unsigned n)
    expects (readable(p, 1u) && writable(p, n))
    ensures (true)
{
    p->write();
}

verified unsigned receives_empty(const Tag* p, unsigned n)
    expects (readable(p, n))
    ensures (true)
{
    return p->constant();
}

verified unsigned after_branch(const unsigned* p, unsigned n)
    expects (readable(p, n))
    ensures (true)
{
    if (n > 0u) {
        const unsigned first = *p;
        return first;
    }
    return *p;
}

int main() {
    return 0;
}
