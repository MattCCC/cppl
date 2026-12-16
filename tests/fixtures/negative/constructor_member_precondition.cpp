// SPEC: CLASS-019, CONTRACT-011
struct Checked {
    unsigned number;
    verified explicit Checked(unsigned n) expects (n > 0u) ensures (number == n) : number(n) {}
};

struct Outer {
    Checked inner;
    unsigned value;
    verified Outer() ensures (value == 1u) : inner(0u), value(1u) {}
};

int main() {
    Outer object;
    return object.value == 1u ? 0 : 1;
}
