// An executable in which a declared unsafe function may destroy an object it
// never constructed: the destructor's coverage rests on that function, so it
// is Conditional, never Checked, and the claim is Unchecked; the constructor,
// whose summary takes only the storage C++ gives every construction, stays
// Checked (SPEC.md MEM-038, MEM-067; RFC 0031 MSP-044).
// tests/e2e/memory_safety_profile.sh pins it in C++17, C++20, C++23 and C++26.
struct Counter {
    Counter(unsigned start) : value(start) {}
    ~Counter() {
        value = 0u;
    }
    unsigned value;
};

verified unsigned leaf(unsigned value)
    ensures (result == value)
{
    return value;
}

unsafe void outside(Counter* c) {
    c->~Counter();
}

int main() {
    Counter c(2u);
    if (c.value == 2u) {
        return 0;
    }
    return 1;
}
