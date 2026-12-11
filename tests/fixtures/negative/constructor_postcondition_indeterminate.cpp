// SPEC: CONTRACT-011, CLASS-004, STORAGE-004
// A constructor's postcondition describes the object it initialized. This one
// reads a member nothing initializes, which holds an indeterminate value where
// the constructor returns, so the clause states nothing about the object.
struct Counter {
    unsigned count;
    unsigned limit;

    verified Counter()
        ensures (count == 0u && limit == limit)
        : count{}
    {
    }
};

int main() {
    const Counter counter;
    return static_cast<int>(counter.count);
}
