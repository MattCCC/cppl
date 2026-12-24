// Callers the resource checker refuses at a call of a function with a
// resource contract (SPEC.md MEM-019, MEM-031, MEM-032, MEM-059): a pointer to
// an object whose lifetime ended, a pointer to storage `delete` released, one
// object passed for two `writable` parameters, a local read after a `writable`
// call left it indeterminate, and a local passed to a guarded parameter, which
// the call consumes, so its lifetime cannot end. None of the callers is
// verified, so only the profile checks them. tests/e2e/memory_safety_profile.sh
// pins each refusal in C++17, C++20, C++23 and C++26.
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

verified void both(unsigned* a, unsigned* b)
    expects (writable(a) && writable(b))
{
    *a = 1u;
    *b = 2u;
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

unsigned ended() {
    unsigned* q = nullptr;
    {
        unsigned x = 1u;
        q = &x;
    }
    return get(q);
}

unsigned released() {
    unsigned* q = new unsigned(3u);
    delete q;
    return get(q);
}

unsigned twice() {
    unsigned x = 0u;
    both(&x, &x);
    x = 1u;
    return x;
}

unsigned read_after() {
    unsigned x = 0u;
    put(&x);
    return x;
}

unsigned consumed() {
    unsigned x = 2u;
    return maybe(&x);
}
