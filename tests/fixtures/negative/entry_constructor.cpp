// SPEC: CONTRACT-011, CONTRACT-012
// A constructor's members have no entry value before it initializes them, and
// a destructor's object is dead after it (SPEC.md 11.10): neither may write
// `old(...)` as this implementation states contracts, and neither is a verified
// function here, so both are refused where they are declared.
struct Counter {
    int count;

    verified Counter(int start) expects(start >= 0) ensures(count == old(count) + start) : count(start) {}

    verified ~Counter() ensures(old(count) >= 0) {}
};

int main() {
    Counter counter(3);
    return counter.count;
}
