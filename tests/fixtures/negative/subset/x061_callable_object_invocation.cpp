// SPEC: CONSTRUCT-061
// RFC 0022: the refused twin of subset/x061_callable_object_invocation.cpp (callable object invocation), the same
// program with one thing changed, so the construct is shown modeled rather than passed over.

struct Adder {
    unsigned base;

    verified unsigned operator()(unsigned x) const
        expects (base < 100u && x < 100u)
        ensures (result == base + x)
    {
        return base + x;
    }
};

verified unsigned probe(Adder adder, unsigned x)
    expects (adder.base < 50u && x < 200u)
    ensures (result == adder.base + x)
{
    return adder(x);
}

int main() {
    return probe(Adder{2u}, 3u) == 5u ? 0 : 1;
}
