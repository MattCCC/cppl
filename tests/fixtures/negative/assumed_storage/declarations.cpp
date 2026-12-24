// SPEC: DECLCOVER-021, DEFINEDBEHAVIOR-011
//
// Each declaration has the compiler believe something of the storage a caller
// hands over that no caller owes: that no other name reaches it, or that it is
// aligned better than its type is.
verified unsigned parameter(unsigned* __restrict p, const unsigned* q)
    expects (writable(p) && readable(q))
    ensures (true)
{
    *p = 1u;
    return *q;
}

verified unsigned reference(unsigned& __restrict p, const unsigned& q)
    ensures (result == q)
{
    p = 1u;
    return q;
}

using Restricted = unsigned* __restrict;

verified unsigned by_an_alias(Restricted p, const unsigned* q)
    expects (writable(p) && readable(q))
    ensures (true)
{
    *p = 1u;
    return *q;
}

struct Cell {
    unsigned value = 0u;

    verified unsigned of_the_object(const unsigned& other) __restrict
        ensures (result == other)
    {
        value = 1u;
        return other;
    }
};

template <class T>
verified unsigned of_an_argument(T p, const unsigned* q)
    expects (writable(p) && readable(q))
    ensures (true)
{
    *p = 1u;
    return *q;
}

unsigned instantiated(unsigned* p) {
    return of_an_argument<unsigned* __restrict>(p, p);
}

typedef unsigned Aligned __attribute__((aligned(64)));

verified unsigned pointee(const Aligned* p)
    expects (readable(p))
    ensures (true)
{
    return *p;
}

verified unsigned referred(const Aligned& x)
    ensures (result == x)
{
    return x;
}

using Handle = const Aligned*;

verified unsigned pointee_by_an_alias(Handle p)
    expects (readable(p))
    ensures (true)
{
    return *p;
}

template <class T> using Slot = const T&;

verified unsigned referred_by_a_template(Slot<Aligned> x)
    ensures (result == x)
{
    return x;
}

verified const Aligned& returned(const unsigned& x)
    ensures (result == x)
{
    return x;
}

typedef const unsigned* Block __attribute__((align_value(64)));

verified unsigned value_by_an_alias(Block p)
    expects (readable(p))
    ensures (true)
{
    return *p;
}

verified unsigned value(const unsigned* p __attribute__((align_value(64))))
    expects (readable(p))
    ensures (true)
{
    return *p;
}

__attribute__((leaf)) verified unsigned calls_back(unsigned x)
    ensures (result == x)
{
    return x;
}

verified bool escaping(const unsigned* p __attribute__((noescape)))
    ensures (result == (p == nullptr))
{
    return p == nullptr;
}

int main() {
    return 0;
}
