// The nearest twins of tests/fixtures/memory_safety/reference_calls.cpp,
// each a plain function C++ may define or not, refused by the resource
// checker's rules: one object bound to two `T&` parameters, an object not
// initialized bound to `const T&` and to `T&`, `delete &r` of a reference
// parameter, and a dynamic object bound after its release
// (SPEC.md MEM-012, MEM-017, MEM-019, MEM-069). The verified function gives
// the unit its checked erased bytes.
// tests/e2e/memory_safety_profile.sh pins each in C++17, C++20, C++23 and
// C++26.
verified unsigned leaf(unsigned value)
    ensures (result == value)
{
    return value;
}

unsigned read(const unsigned& r) {
    return r;
}

void write(unsigned& r) {
    r = 2u;
}

void two(unsigned& a, unsigned& b) {
    a = 1u;
    b = 2u;
}

unsigned same_twice() {
    unsigned x = 1u;
    two(x, x);
    return x;
}

unsigned uninitialized() {
    unsigned x;
    return read(x);
}

unsigned out_parameter() {
    unsigned x;
    write(x);
    return x;
}

void destroy(unsigned& r) {
    delete &r;
}

unsigned released() {
    unsigned* p = new unsigned(1u);
    delete p;
    return read(*p);
}
