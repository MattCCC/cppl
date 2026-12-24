// Scoped objects of classes with user-provided constructors and destructors
// under the profile: each constructor and destructor the unit defines, in
// the class or out of it, and one defaulted where it is defined, is covered
// against the summary its rule derives of the object `this` designates; each
// function constructing objects in nested scopes, leaving them by early
// returns, and allocating after an object is constructed, so that its
// destructor runs on the exceptional edge too, is covered against them
// (SPEC.md MEM-067). Each is an open entry of the modular claim, which is
// Conditional. The verified function gives the unit its checked erased bytes.
struct Counter {
    Counter(unsigned start) : value(start), steps(0u) {}
    ~Counter() {
        steps = value;
    }
    unsigned value;
    unsigned steps;
};

struct Outside {
    Outside(unsigned v);
    ~Outside();
    unsigned v;
};

Outside::Outside(unsigned v) : v(v) {}

Outside::~Outside() {}

struct Late {
    Late();
    ~Late();
    unsigned a = 1u;
};

Late::Late() = default;

Late::~Late() = default;

verified unsigned leaf(unsigned value)
    ensures (result == value)
{
    return value;
}

unsigned nested(bool early, bool earlier) {
    Counter outer(1u);
    {
        Outside inner(2u);
        if (earlier) {
            return inner.v;
        }
        {
            Counter innermost(3u);
            if (early) {
                return innermost.value;
            }
        }
    }
    Late late;
    return outer.value + late.a;
}

unsigned allocated() {
    Counter kept(4u);
    unsigned* p = new unsigned(5u);
    const unsigned v = *p;
    delete p;
    return kept.value + v;
}
