// Reference parameters under the memory safety profile: a scalar and a class
// object by `const T&` and `T&`, a member function taking a reference, and
// callers binding a local, an element, a member and a dynamic object. Each
// summary takes more than C++ gives a caller, so each function with an
// external-linkage reference parameter is an open entry of this object's
// claim, which is Conditional; one of internal linkage is not
// (SPEC.md MEM-041, MEM-069; RFC 0031 MSP-044). The verified function gives
// the unit its checked erased bytes.
// tests/e2e/memory_safety_profile.sh compiles it in C++17, C++20, C++23 and
// C++26.
verified unsigned leaf(unsigned value)
    ensures (result == value)
{
    return value;
}

struct Pair {
    unsigned a;
    unsigned b;
};

struct Cell {
    unsigned v;
    void take(const unsigned& x) {
        v = x;
    }
    void give(unsigned& out) const {
        out = v;
    }
};

unsigned read(const unsigned& r) {
    return r;
}

void write(unsigned& r) {
    r = 2u;
}

void swap_in(Pair& p) {
    const unsigned t = p.a;
    p.a = p.b;
    p.b = t;
}

unsigned first(const Pair& p) {
    return p.a;
}

static unsigned twice(const unsigned& r) {
    const unsigned once = read(r);
    return once + r;
}

unsigned callers() {
    unsigned x = 1u;
    write(x);
    unsigned a[3] = {1u, 2u, 3u};
    write(a[1]);
    Pair p{1u, 2u};
    swap_in(p);
    write(p.b);
    unsigned* d = new unsigned(4u);
    write(*d);
    const unsigned v = read(*d);
    delete d;
    Cell c{5u};
    c.take(x);
    c.give(x);
    const unsigned y = read(a[2]);
    const unsigned z = first(p);
    const unsigned w = twice(x);
    return x + y + z + w + v;
}
