// SPEC: CONTRACT-011, CLASS-019, TERMINATION-008.
// The second component reads an inherited member under a conversion.
struct Base {
    unsigned value;
    verified explicit Base(unsigned n)
        ensures (value == n)
        : value(n) {}
};
struct Counter : Base {
    verified explicit Counter(unsigned n)
        ensures (value == n)
        : Base(n) {}
    verified Counter(unsigned n, bool)
        ensures (value == n)
        decreases (n, @N(value) + 1)
        : Counter(n) {}
};
int main() {
    return Counter(4u, true).value == 4u ? 0 : 1;
}
