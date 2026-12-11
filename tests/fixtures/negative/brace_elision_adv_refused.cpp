// SPEC: CONSTRUCT-112, EXPR-002
// Aggregate initializers whose left-out braces this implementation does not
// match by position, attacked (SPEC.md CONSTRUCT-112, EXPR-002). A nested
// member of a class with a base, and a base itself, given elements without
// braces; a nested member of a class that declares a constructor, which would
// take the element; a value of another record that begins a nested member's
// members, the same within braces given for the outer member, and a value of
// the member's own type; and a string literal for a character array member,
// alone, braced, nested or in an array of records, before another element.
// Each is refused by name, before any claim is weighed. The forms the
// language does match are in `brace_elision_adversarial.cpp`.

struct A {
    unsigned x;
};

struct B {
    A a;
    unsigned y;
};

struct C {
    B b;
    unsigned z;
};

struct In {
    unsigned a;
    unsigned b;
};

struct Out {
    In in;
    unsigned c;
};

struct Base {
    unsigned a;
};

struct Derived : Base {
    unsigned z;
};

struct HasDerived {
    Derived d;
    unsigned w;
};

struct Ctor {
    unsigned a;
    Ctor(unsigned v) : a(v) {}
};

struct WithCtor {
    Ctor c;
    unsigned w;
};

struct Bytes {
    unsigned char s[4];
    unsigned n;
};

verified unsigned based(unsigned x)
    ensures (result == 3u)
{
    const HasDerived h{x, 2u, 3u};
    return h.w;
}

verified unsigned based_top(unsigned x)
    ensures (result == 2u)
{
    const Derived d{x, 2u};
    return d.z;
}

verified unsigned constructed(unsigned x)
    ensures (result == 6u)
{
    const WithCtor w{x, 6u};
    return w.w;
}

verified unsigned other_record(unsigned x)
    ensures (result == 1u)
{
    const A a{x};
    const C c{a, 1u, 2u};
    return c.z;
}

verified unsigned mixed(unsigned x)
    ensures (result == 1u)
{
    const A a{x};
    const C c{{a, 1u}, 2u};
    return c.z;
}

verified unsigned own_type(unsigned x)
    ensures (result == 2u)
{
    const In in{x, 2u};
    const Out o{in, 3u};
    return o.c;
}

verified unsigned text(unsigned x)
    ensures (result == 0u)
{
    const Bytes b{"abc", 5u};
    return b.n;
}

struct Text {
    char s[4];
    char c;
};

struct Nest {
    Text t;
    char d;
};

verified unsigned braced_text(unsigned x)
    ensures (result == 0u)
{
    const Text t{{"abc"}, 'x'};
    return static_cast<unsigned>(t.c);
}

verified unsigned nested_text(unsigned x)
    ensures (result == 0u)
{
    const Nest n{"abc", 'x', 'y'};
    return static_cast<unsigned>(n.d);
}

verified unsigned listed_text(unsigned x)
    ensures (result == 0u)
{
    const Text ts[2] = {"abc", 'x', "def", 'y'};
    return static_cast<unsigned>(ts[1].c);
}
