// An executable whose every caller of a function with a resource contract is
// checked: its claim is closed and Checked, and no function is an open entry
// (SPEC.md MEM-041, MEM-043, MEM-059; RFC 0031 MSP-042, MSP-044).
// tests/e2e/memory_safety_profile.sh links and runs it in C++17, C++20, C++23
// and C++26.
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

int main()
{
    unsigned x = 1u;
    put(&x);
    x = 2u;
    const unsigned got = get(&x);
    if (got == 2u) {
        return 0;
    }
    return 1;
}
