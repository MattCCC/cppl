// The refused twin of memory_safety/pointer_contracts.cpp: `local_passed`
// passes a pointer to a local whose lifetime has ended, so it holds nothing the
// callee's contract requires, and the resource checker refuses the call
// (SPEC.md MEM-019, MEM-059).
verified unsigned get(unsigned* p)
    expects (readable(p))
    ensures (result == result)
{
    return *p;
}

verified void put(unsigned* p)
    expects (writable(p))
{
    *p = 5u;
}

verified unsigned maybe(unsigned* p)
    expects (p == nullptr || readable(p))
    ensures (result == result)
{
    if (p != nullptr) {
        return *p;
    }
    return 0u;
}

verified unsigned forward(unsigned* p)
    expects (readable(p))
    ensures (result == result)
{
    const unsigned got = get(p);
    return got;
}

unsigned local_passed()
{
    unsigned* q = nullptr;
    {
        unsigned x = 1u;
        q = &x;
    }
    return get(q);
}

unsigned pointer_passed()
{
    unsigned x = 4u;
    unsigned* q = &x;
    return get(q);
}

unsigned none_passed()
{
    return maybe(nullptr);
}
