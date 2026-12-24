// An executable whose every call binding a reference is checked: each
// summary takes more than C++ gives a caller, so each function with a
// reference parameter is covered only for checked callers, and every caller
// is one here: the claim is closed and Checked, with no open entry
// (SPEC.md MEM-041, MEM-043, MEM-069; RFC 0031 MSP-044).
// tests/e2e/memory_safety_profile.sh links and runs it in C++17, C++20, C++23
// and C++26.
struct Pair {
    unsigned a;
    unsigned b;
};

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

void swap_in(Pair& p) {
    const unsigned t = p.a;
    p.a = p.b;
    p.b = t;
}

int main() {
    unsigned x = 1u;
    write(x);
    Pair p{1u, 2u};
    swap_in(p);
    const unsigned y = read(x);
    if (y == 2u && p.a == 2u && p.b == 1u) {
        return 0;
    }
    return 1;
}
