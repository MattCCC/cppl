// The same where the type stands in the signature itself: what a reference
// refers to, what a function returns, and a parameter `decltype` has the type of.
struct Pair {
    unsigned first;
    unsigned second;
};

namespace m {
type Pair = ::Pair where (self.first <= self.second);
}

namespace k {
using m::Pair;

verified void reference(Pair& pair)
    ensures (true)
{
    pair.second = 0u;
}

verified Pair made()
    ensures (true)
{
    return ::Pair{2u, 1u};
}
}

verified void computed(decltype(static_cast<m::Pair*>(nullptr)) pair)
    expects (readable(pair) && writable(pair))
    ensures (true)
{
    pair->second = 0u;
}

int main() {
    return 0;
}
