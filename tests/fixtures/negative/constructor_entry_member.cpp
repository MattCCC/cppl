// SPEC: CONTRACT-011, CONTRACT-009
// A constructor's members hold no value on its entry, before it initializes
// them, so its postcondition may not read one in the entry state: `old(count)`
// names no value, though `old(start)`, a parameter's, does. Were it admitted,
// a caller would learn the value its uninitialized object held.
struct Counter {
    unsigned count;

    verified Counter(unsigned start)
        ensures (count == old(start) && count == old(count)) : count(start) {}
};

int main() {
    const Counter counter(3u);
    return static_cast<int>(counter.count);
}
