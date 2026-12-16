// SPEC: CONSTRUCT-112, EXPR-002
// Aggregate initializers whose left-out braces this implementation does not
// match by position, attacked (SPEC.md CONSTRUCT-112, EXPR-002). A nested
// member of a class with a base, and a base itself, given elements without
// braces; a nested member of a class that declares a constructor, which would
// take the element; a value of a class deriving from the member's, and one of the
// member's own class whose copy runs a constructor the class provides; and a
// string literal for a character array member, alone, braced, nested or in an
// array of records, before another element.
// Each is refused by name, before any claim is weighed. The forms the
// language does match are in `brace_elision_adversarial.cpp`.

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

// A value of a class deriving from the member's converts to that class, which
// this implementation does not follow there.
struct HasBase {
    Base b;
    unsigned w;
};

verified unsigned sliced(unsigned x)
    ensures (result == 2u)
{
    const Derived d{{x}, 1u};
    const HasBase h{d, 2u};
    return h.w;
}

// A class whose copy runs a constructor of its own, held by the last case: the
// copy is not the value it copies.
struct Own {
    unsigned v;
    Own(unsigned given) : v(given) {}
    Own(const Own& other) : v(other.v + 1u) {}
};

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

struct HasOwn {
    Own own;
    unsigned w;
};

verified unsigned copied_member(const Own& given)
    ensures (result == given.v)
{
    const HasOwn h{given, 2u};
    return h.own.v;
}
