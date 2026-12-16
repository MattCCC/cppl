// SPEC: REFINE-008, REFINE-015, EXPR-002
// A static method has no this, but evaluating the written object expression
// changes n before the call argument is evaluated. Dropping that expression
// would derive the wrong index (5 instead of 3) under substitution.
type Index(unsigned n) = unsigned where (self < n);
struct Limit { static constexpr unsigned above(unsigned n) { return n + 1u; } };
constexpr unsigned bound(unsigned n) { return (n -= 2u, Limit{}).above(n); }
template <unsigned N, unsigned Bound = bound(N)>
using Local = Index<Bound>;
verified Local<4u> receiver_effect()
{
    return 4u;
}
int main() { return 0; }
