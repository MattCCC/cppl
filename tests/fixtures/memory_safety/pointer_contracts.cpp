// Pointer parameters with resource contracts (SPEC.md MEM-059). The summary
// of each verified function is derived from the capabilities its `expects`
// states, an unguarded one retained by the caller, and every function is
// checked against its own and every call against its callee's in one
// certificate document: a read through a `readable` parameter, a write through
// a `writable` one, a guarded parameter used on the route its null test opens,
// and callers passing `&` of a local, a local pointer, a parameter and
// `nullptr`. tests/e2e/memory_safety_profile.sh compiles it in C++17, C++20,
// C++23 and C++26.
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
    unsigned x = 1u;
    const unsigned got = get(&x);
    put(&x);
    x = 2u;
    return got + x;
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
