// Contracts the verification accepts and the memory safety profile derives no
// summary of, so the function is not covered and says why (SPEC.md MEM-029,
// MEM-059): `readable(p) && writable(p)` states a share and the whole of one
// object, more than the whole, and a sized capability is not modeled yet. A
// function that is not verified states no contract, so its pointer parameter
// is refused by name (MEM-052). tests/e2e/memory_safety_profile.sh pins each
// refusal in C++17, C++20, C++23 and C++26.
verified unsigned swap_in(unsigned* p)
    expects (readable(p) && writable(p))
    ensures (result == result)
{
    const unsigned first = *p;
    *p = 5u;
    return first;
}

verified unsigned first_of(unsigned* p, unsigned n)
    expects (readable(p, n) && n > 0u)
    ensures (result == result)
{
    return *p;
}

unsigned plain(unsigned* p) {
    return *p;
}
