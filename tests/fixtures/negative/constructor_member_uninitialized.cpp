// SPEC: CLASS-019, DEFINEDBEHAVIOR-010
struct Partial {
    unsigned known;
    unsigned unknown;
    verified Partial() ensures (known == 1u) : known(1u) {}
};

struct Outer {
    Partial inner;
    verified Outer() ensures (inner.known == 1u) : inner() {}
};

verified unsigned read_unknown() ensures (result == 0u) {
    Outer object;
    return object.inner.unknown;
}

int main() {
    return 0;
}
