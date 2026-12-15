// SPEC: DEP-002, DEP-006, DEP-007
// Parameters and results whose refinement reads an earlier parameter: the
// parameter's membership is a premise of the body and of every claim the
// declaration makes, and a caller owes it for the arguments it passes.
// The refused counterparts are driven by `negative/dependent_signatures.sh`.

#include <cstdio>

type Index(unsigned n) = unsigned where (self < n);
type Window(unsigned lo, unsigned hi) = unsigned where (lo <= self && self < hi);
type Small = unsigned where (self < 10u);
type Positive = unsigned where (self > 0u);
namespace lib {
type Slot(unsigned n) = unsigned where (self <= n);
}

// A law and a proof range over the members alone.
law one(unsigned n, Index<n> i)
    proves (i < n);
law several(unsigned n, Index<n> i, unsigned m, Window<i, m> j)
    proves (i < n && i <= j && j < m);
law chained(unsigned n, Index<n> i, Index<i> j)
    proves (j < n);
law premised(unsigned n, Index<n> i)
    expects (n <= 4u)
    proves (i < 4u);
// The index is owed defined, which the divisor's own refinement proves.
law divided(unsigned n, Positive d, Index<(n / d)> i)
    proves (i <= i);
// So is one that divides only where the divisor is not zero.
law guarded(unsigned n, unsigned d, Index<(d == 0u ? 1u : n / d)> i)
    proves (i <= i);
law same(unsigned n, Index<n> i)
    proves (Eq<unsigned>(i, i));
proof same_holds(unsigned n, Index<n> i)
    proves (same(n, i))
{
    refl;
}

verified unsigned within(const unsigned n, const Index<n> i)
    ensures (result < n)
{
    return i;
}

// Each parameter may read any before it, a dependent one included.
verified unsigned upper(const unsigned n, const Index<n> i, const unsigned m, const Window<i, m> j)
    ensures (result < m && i <= j)
{
    return j;
}

verified auto checked(const unsigned n, const unsigned i) -> Index<n>
    expects (i < n)
{
    return i;
}

verified auto placed(const unsigned n, const Index<n> i) -> Window<i, n> {
    return i;
}

// A caller establishes each membership for the arguments it writes.
verified unsigned called()
    ensures (result < 12u)
{
    return upper(4u, 3u, 9u, 5u) + within(4u, checked(4u, 0u)) - within(1u, 0u);
}

verified unsigned through(const unsigned n, const Index<n> i)
    ensures (i <= result && result < n)
{
    return placed(n, i);
}

// The definition owes what the declaration promised, over the same members.
verified unsigned declared(const unsigned n, const Index<n> i)
    ensures (result < n);

verified unsigned declared(const unsigned n, const Index<n> i)
    ensures (result < n)
{
    return i;
}

// A template's parameters depend on each other, and on its arguments.
template <unsigned Extra, class T>
verified auto shifted(const unsigned n, const Index<n + Extra> i, T) -> Index<n + Extra> {
    return i;
}

verified unsigned instantiated()
    ensures (result < 13u)
{
    return shifted<2u>(4u, 5u, 1) + shifted<3u>(4u, 6u, 1u);
}

// The parameter hides the constant of its name.
constexpr unsigned hidden = 2u;

verified unsigned shadowed(const unsigned hidden, const Index<hidden> i)
    ensures (result < hidden)
{
    return i;
}

verified unsigned past_the_constant()
    ensures (result < 9u)
{
    return shadowed(9u, 5u);
}

// The family may be qualified, and the index refined or narrower.
verified unsigned qualified(const unsigned n, const lib::Slot<n> i)
    ensures (result <= n)
{
    return i;
}

verified unsigned refined(const Small n, const Index<n> i)
    ensures (result < 9u)
{
    return i;
}

verified unsigned narrow(const unsigned char n, const Index<n> i)
    ensures (result < 255u)
{
    return i;
}

int main() {
    std::printf("%u %u %u %u\n", within(3u, 2u), called(), through(8u, 7u), declared(5u, 4u));
    std::printf("%u %u %u\n", instantiated(), past_the_constant(), qualified(3u, 3u));
    std::printf("%u %u\n", refined(9u, 8u), narrow(255, 254u));
    return 0;
}
