// A constructor the resource checker refuses, reading a member it has not
// written (MEM-011): that constructor is not covered, and neither is any
// function constructing an object of its class, each saying so, while the
// class's destructor, another class and a function constructing only that
// one stay covered (SPEC.md MEM-058, MEM-067).
struct Early {
    Early() {
        b = a;
    }
    ~Early() {}
    unsigned a;
    unsigned b;
};

struct Counter {
    Counter(unsigned start) : value(start) {}
    ~Counter() {}
    unsigned value;
};

verified unsigned leaf(unsigned value)
    ensures (result == value)
{
    return value;
}

unsigned early() {
    Early e;
    return e.b;
}

unsigned also_early(bool c) {
    if (c) {
        Early e;
    }
    return 1u;
}

unsigned unrelated() {
    Counter c(3u);
    return c.value;
}
