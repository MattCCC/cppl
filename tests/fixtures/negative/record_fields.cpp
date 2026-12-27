// SPEC: VERIFIED-039, VERIFIED-040, STORAGE-002, MEM-007
struct Counters {
    unsigned reads;
    unsigned writes;
};

verified unsigned same_field(Counters& p, const Counters& q)
    ensures (result == old(q.reads))
{
    p.reads = 1u;
    return q.reads;
}

verified unsigned same_scalar(Counters& p, unsigned& q)
    ensures (result == old(q))
{
    p.writes = 1u;
    return q;
}

verified unsigned enclosing_object(unsigned& p, Counters& q)
    ensures (result == old(q.writes))
{
    p = 1u;
    return q.writes;
}

verified unsigned stale_field(Counters& p, Counters& q)
    ensures (result == old(p.reads))
{
    q.writes = 2u;
    q.reads = 1u;
    return p.reads;
}

verified unsigned repeat_same(Counters& p, const Counters& q)
    ensures (result == old(q.reads))
{
    unsigned i = 0u;
    while (i < 3u)
        invariant (i <= 3u)
        decreases (3u - i)
    {
        p.reads = i;
        ++i;
    }
    return q.reads;
}

int main() { return 0; }
