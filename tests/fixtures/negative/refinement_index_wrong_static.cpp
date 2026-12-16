// SPEC: REFINE-008, REFINE-015, TEMPLATE-001
// The same spelling in a different namespace cannot narrow this bound.
type Index(unsigned n) = unsigned where (self < n);
struct Limit { static constexpr unsigned above(unsigned n) { return n + 1u; } };
namespace other {
struct Limit { static constexpr unsigned above(unsigned n) { return n + 5u; } };
}
template <unsigned N, unsigned Bound = other::Limit::above(N)>
using Remote = Index<Bound>;
verified unsigned wrong_static(Remote<3u> n)
    ensures (result < 4u)
{
    return n;
}
int main() { return 0; }
