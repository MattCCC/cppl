// An executable in which a declared unsafe function may bind a reference to
// an object it does not know to be alive: the coverage of each function with
// a reference parameter rests on that function, so it is Conditional, never
// Checked, and the claim is Unchecked; the functions without one stay
// Checked (SPEC.md MEM-038, MEM-069; RFC 0031 MSP-044).
// tests/e2e/memory_safety_profile.sh pins it in C++17, C++20, C++23 and C++26.
verified unsigned leaf(unsigned value)
    ensures (result == value)
{
    return value;
}

unsigned read(const unsigned& r) {
    return r;
}

void write(unsigned& r) {
    r = 2u;
}

unsafe void outside(unsigned* p) {
    write(*p);
}

int main() {
    unsigned x = 1u;
    const unsigned y = read(x);
    if (y == 1u) {
        return 0;
    }
    return 1;
}
