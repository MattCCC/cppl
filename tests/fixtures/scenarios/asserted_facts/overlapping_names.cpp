// SPEC: DECLCOVER-021, VERIFIED-039
// Two names may reach one object where no `__restrict` says otherwise, and a
// claim holds however the caller binds them.

verified unsigned true_plain_references(unsigned& p, const unsigned& q)
    ensures (result == q)
{
    p = 1u;
    return q;
}

verified unsigned true_plain_parameters(unsigned* p, unsigned* q)
    expects (writable(p) && readable(q))
    ensures (true)
{
    *p = 1u;
    return *q;
}

int main() {
    unsigned both = 7u;
    const bool written = true_plain_references(both, both) == 1u;
    both = 7u;
    return written && true_plain_parameters(&both, &both) == 1u ? 0 : 1;
}
