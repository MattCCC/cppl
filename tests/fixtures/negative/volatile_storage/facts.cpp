// A write of volatile storage is an effect: what was known of any storage it may
// reach does not outlive it, and it owes the refinement of what it changes.
type Positive = unsigned where (self > 0u);

struct Registers
{
    unsigned status;
    Positive limit;
};

// p may designate what q does.
verified bool known_of_an_alias(volatile Registers* p, const Registers* q)
    expects (writable(p) && readable(q))
    ensures (result)
{
    const unsigned before = q->status;
    p->status = 1u;
    return q->status == before;
}

verified bool known_of_a_member(volatile Registers* p, const unsigned* n)
    expects (writable(p) && readable(n))
    ensures (result)
{
    const unsigned before = *n;
    p->status = 1u;
    return *n == before;
}

verified void started(volatile Registers* p)
    expects (writable(p))
    ensures (true)
{
    p->status = 1u;
}

verified bool known_before_a_call(volatile Registers* p, const Registers* q)
    expects (writable(p) && readable(q))
    ensures (result)
{
    const unsigned before = q->status;
    started(p);
    return q->status == before;
}

verified void out_of_its_refinement(volatile Registers* p)
    expects (writable(p))
    ensures (true)
{
    p->limit = 0u;
}

int main()
{
    return 0;
}
