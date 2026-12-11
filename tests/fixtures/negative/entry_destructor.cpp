// SPEC: CONTRACT-012
// A destructor's object is dead after it (SPEC.md 11.10), so it may not write
// `old(...)` as this implementation states contracts, and it is not a verified
// function here, so it is refused where it is declared.
struct Counter {
    int count;

    explicit Counter(int start) : count(start) {}

    verified ~Counter() ensures(old(count) >= 0) {}
};

int main() {
    Counter counter(3);
    return counter.count;
}
