// An executable in which a declared unsafe function may call a function with
// a resource contract without meeting it: that function's coverage rests on
// the unsafe one, so it is Conditional, never Checked, and the claim is
// Unchecked; under memory-safe-strict both are refused (SPEC.md MEM-038,
// MEM-059; RFC 0031 MSP-044). tests/e2e/memory_safety_profile.sh pins both in
// C++17, C++20, C++23 and C++26.
verified unsigned get(unsigned* p)
    expects (readable(p))
    ensures (result == result)
{
    return *p;
}

unsafe unsigned outside(unsigned* p) {
    return get(p + 1);
}

int main() {
    unsigned x = 1u;
    const unsigned got = get(&x);
    if (got == 1u) {
        return 0;
    }
    return 1;
}
