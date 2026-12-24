// A spelling this implementation does not follow to a declaration may name a
// refinement, and is refused where a body reads it. The first three functions
// break one: a using-declaration names a refinement that is called what its base
// type is, or something else. The contract of the last is false: its pointee is
// what an alias template forms of its parameter, which is not followed either.
struct Pair {
    unsigned first;
    unsigned second;
};

namespace m {
type Pair = ::Pair where (self.first <= self.second);
type Ordered = ::Pair where (self.first <= self.second);
}

template <class T>
using Indirect = T**;

namespace k {
using m::Ordered;
using m::Pair;

verified void same_name(Pair* pair)
    expects (readable(pair) && writable(pair))
    ensures (true)
{
    pair->second = 0u;
}

verified void other_name(Ordered* pair)
    expects (readable(pair) && writable(pair))
    ensures (true)
{
    pair->second = 0u;
}

verified unsigned local_of_same_name(unsigned x)
    ensures (result == x)
{
    Pair pair{2u, 1u};
    return x + pair.first - pair.first;
}

verified unsigned formed(Indirect<unsigned> pointers)
    expects (readable(pointers))
    ensures (result == 1u)
{
    return *pointers == nullptr ? 1u : 2u;
}
}

int main() {
    return 0;
}
