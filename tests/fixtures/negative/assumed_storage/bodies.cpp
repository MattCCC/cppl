// SPEC: DECLCOVER-021, DEFINEDBEHAVIOR-011
//
// The same promises made inside a body: by a local, a member, a call and a
// lambda.
typedef unsigned Aligned __attribute__((aligned(64)));

struct Handle {
    const Aligned* p;
    unsigned* __restrict own;
};

unsigned taking(const Aligned& x);

verified unsigned local(unsigned& x)
    ensures (result == 1u)
{
    unsigned* __restrict p = &x;
    *p = 1u;
    return x;
}

verified unsigned local_reference(const unsigned& x)
    ensures (result == x)
{
    const Aligned& same = x;
    return same;
}

verified unsigned member(const Handle& h)
    expects (h.p != nullptr && readable(h.p))
    ensures (true)
{
    return *h.p;
}

verified bool restricted_member(const Handle& h)
    ensures (true)
{
    return h.own == nullptr;
}

verified unsigned handed_on(const unsigned& x)
    ensures (true)
{
    return taking(x);
}

verified unsigned in_a_lambda(const unsigned& x)
    ensures (result == x)
{
    const auto read = [](const Aligned& y) {
        return y;
    };
    return read(x);
}

int main() {
    return 0;
}
