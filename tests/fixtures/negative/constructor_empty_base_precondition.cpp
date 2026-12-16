// SPEC: CLASS-019, CONTRACT-011
struct Checked {
    verified explicit Checked(unsigned n) expects (n > 0u) ensures (true) {}
};

struct Outer : Checked {
    unsigned value;
    verified Outer() ensures (value == 1u) : Checked(0u), value(1u) {}
};

int main() {
    Outer object;
    return object.value == 1u ? 0 : 1;
}
