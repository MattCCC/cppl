// Reference forms the memory safety profile does not model, each refused by
// name: an rvalue reference, a reference to an array, a reference result, a
// temporary bound to `const T&`, a constructor with a reference parameter,
// a function with both a reference and a pointer parameter, and an element
// at an index that is not a literal (SPEC.md MEM-069). The verified function
// gives the unit its checked erased bytes.
// tests/e2e/memory_safety_profile.sh pins each in C++17, C++20, C++23 and
// C++26.
verified unsigned leaf(unsigned value)
    ensures (result == value)
{
    return value;
}

unsigned read(const unsigned& r)
{
    return r;
}

unsigned moved(unsigned&& r)
{
    return r;
}

unsigned whole(const unsigned (&a)[2])
{
    return a[0];
}

unsigned& same(unsigned& r)
{
    return r;
}

unsigned literal()
{
    return read(1u);
}

struct Made {
    Made(const unsigned& x) : v(x) {}
    unsigned v;
};

void mixed(unsigned* p, unsigned& r)
{
    r = 1u;
}

unsigned indexed(unsigned i)
{
    unsigned a[2] = {1u, 2u};
    return read(a[i]);
}
