// Forms of constructed objects the profile does not model, each refused by
// name (SPEC.md MEM-047, MEM-050, MEM-056, MEM-066, MEM-067): a copy of an
// object of a class with a user-provided constructor, a copy constructor
// defaulted where it is defined, a temporary of such a class, a `new` of one,
// and the two routes by which control could leave a scope without the
// lowering's destruction at its end, `goto` and `switch`.
struct Counter {
    Counter(unsigned start) : value(start) {}
    ~Counter() {}
    unsigned value;
};

struct Copied {
    Copied(unsigned v) : v(v) {}
    Copied(const Copied& other);
    unsigned v;
};

Copied::Copied(const Copied& other) = default;

verified unsigned leaf(unsigned value)
    ensures (result == value)
{
    return value;
}

unsigned copied() {
    Counter c(1u);
    Counter d = c;
    return d.value;
}

unsigned temporary() {
    return Counter(1u).value;
}

unsigned allocated() {
    Counter* c = new Counter(1u);
    const unsigned v = c->value;
    delete c;
    return v;
}

unsigned jumped(bool c) {
    {
        Counter k(1u);
        if (c) {
            goto out;
        }
    }
out:
    return 0u;
}

unsigned switched(unsigned c) {
    switch (c) {
        case 0u: {
            Counter k(1u);
            return k.value;
        }
        default:
            break;
    }
    return 0u;
}
