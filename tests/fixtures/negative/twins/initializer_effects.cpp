// SPEC: CLASS-004, CONTRACT-011, EXPR-002, EXPR-020
// The second initializer reads what the first left in the parameter, one more
// than the value on entry, so `after` is not the value on entry plus one.
struct Counter {
    unsigned before;
    unsigned after;

    verified explicit Counter(unsigned value)
        expects (value <= 50u)
        ensures (before == value && after == value + 1u)
        : before(value++), after(++value)
    {}
};

int main() {
    const Counter counter(3u);
    return counter.before == 3u ? 0 : 1;
}
