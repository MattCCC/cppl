// Verified functions declared before they are defined (SPEC.md TU-003,
// MEM-059, MEM-060). Each verified declaration of a function is read with the
// body of the one definition it resolves to, and the declarations of one
// function state one contract. `counted` is called before its definition, and
// its loop is the one its verification proved to end; `put` is checked against
// the summary its declaration and its definition both state, and its caller
// against it. tests/e2e/memory_safety_profile.sh compiles it in C++17, C++20,
// C++23 and C++26. The refused twin is declared_otherwise.cpp.
verified unsigned counted(unsigned n)
    ensures (result == n);

verified void put(unsigned* p)
    expects (writable(p));

unsigned before(unsigned n)
{
    const unsigned got = counted(n);
    return got;
}

verified unsigned counted(unsigned n)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        i = i + 1u;
    }
    return i;
}

verified void put(unsigned* p)
    expects (writable(p))
{
    *p = 5u;
}

unsigned stored()
{
    unsigned x = 1u;
    put(&x);
    x = 2u;
    return x;
}
