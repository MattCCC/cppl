// An executable whose every construction and destruction is checked: the
// destructor's summary takes the object initialized whole, more than C++
// gives a caller of it, so it is covered only for checked callers, and every
// caller is one here: the claim is closed and Checked, with no open entry
// (SPEC.md MEM-041, MEM-043, MEM-067; RFC 0031 MSP-042, MSP-044).
// tests/e2e/memory_safety_profile.sh links and runs it in C++17, C++20, C++23
// and C++26.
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

int main() {
    Counter c(2u);
    {
        Counter d(3u);
        if (d.value != 3u) {
            return 1;
        }
    }
    if (c.value == 2u) {
        return 0;
    }
    return 1;
}
