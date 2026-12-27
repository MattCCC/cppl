// SPEC: VERIFIED-039, VERIFIED-040, STORAGE-002, MEM-007
struct Counters {
    unsigned reads;
    unsigned writes;
};

verified unsigned observe(Counters& p, const Counters& q)
    ensures (result == old(q.reads))
{
    ++p.writes;
    return q.reads;
}

verified void reset(Counters& p, Counters& q)
    ensures (p.reads == 0u && q.writes == 1u)
{
    p.reads = 0u;
    q.writes = 1u;
}

verified unsigned repeat(Counters& p, const Counters& q)
    ensures (result == old(q.reads))
{
    unsigned i = 0u;
    while (i < 3u)
        invariant (i <= 3u)
        decreases (3u - i)
    {
        p.writes = i;
        ++i;
    }
    return q.reads;
}

int main() {
    Counters a{4u, 5u};
    Counters b{6u, 7u};
    if (observe(a, a) != 4u || observe(a, b) != 6u || a.writes != 7u)
        return 1;
    reset(a, b);
    if (a.reads != 0u || a.writes != 7u || b.reads != 6u || b.writes != 1u)
        return 2;
    reset(b, b);
    if (b.reads != 0u || b.writes != 1u)
        return 3;
    return repeat(a, a) == 0u && repeat(b, a) == 0u && a.writes == 2u && b.writes == 2u ? 0 : 4;
}
