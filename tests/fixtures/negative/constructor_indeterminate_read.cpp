// SPEC: CONTRACT-011, DEFINEDBEHAVIOR-010, STORAGE-004
// A member the constructor leaves uninitialized holds an indeterminate value
// at the caller, which a read owes a write before.
struct Counter {
    unsigned count;
    unsigned limit;

    verified Counter()
        ensures (count == 0u)
        : count{}
    {
    }
};

verified unsigned limit_of()
    ensures (true)
{
    Counter counter;
    return counter.limit;
}

int main() {
    return static_cast<int>(limit_of()) * 0;
}
