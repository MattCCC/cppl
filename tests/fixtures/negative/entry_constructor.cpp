// SPEC: CONTRACT-011
// A constructor's members have no entry value before it initializes them
// (SPEC.md 11.10), so its postcondition may not read one with `old(...)`: the
// constructor is verified, and the clause is refused where it is written. The
// destructor's case is `entry_destructor.cpp`.
struct Counter {
    int count;

    verified Counter(int start) expects(start >= 0) ensures(count == old(count) + start) : count(start) {}
};

int main() {
    Counter counter(3);
    return counter.count;
}
