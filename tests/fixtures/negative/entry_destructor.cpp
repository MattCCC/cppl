// SPEC: CONTRACT-012
// A destructor's object is dead after it (SPEC.md 11.10), so its postcondition
// reads a member only as `old(...)`, the value it held on entry. That value is
// whatever the object held when it was destroyed: nothing here bounds it, so
// the claim is refused by the kernel.
struct Counter {
    int count;

    explicit Counter(int start) : count(start) {}

    verified ~Counter() ensures(old(count) >= 0) {}
};

int main() {
    Counter counter(3);
    return counter.count;
}
