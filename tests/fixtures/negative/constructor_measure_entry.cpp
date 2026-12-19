// SPEC: CONTRACT-011, TERMINATION-008. The initializer does not
// establish an entry value, even for a nonrecursive constructor.
struct Meter {
    unsigned value;
    verified explicit Meter(unsigned n)
        ensures (value == n)
        decreases (value)
        : value(n) {}
};
int main() {
    return Meter(4u).value == 4u ? 0 : 1;
}
