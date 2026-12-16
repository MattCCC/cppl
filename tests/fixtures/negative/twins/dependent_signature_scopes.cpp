// Refused twin of fixtures/dependent_signature_scopes.cpp (tests/negative/refused_twins.sh):
// the same program, except that `farthest` names the nearest family, which
// allows the bound itself, where it claims what the global one states.
// SPEC: DEP-002, DEP-006, DEP-007, R.16
// A parameter or a result refined by an earlier parameter of a member function,
// beside default arguments, over families of equal spelling, and past a name a
// later parameter hides. Every index means what C++'s lookup where the type is
// written makes it mean. The refused counterparts are driven by
// `negative/dependent_signatures.sh`.

#include <cstdio>

type Index(unsigned n) = unsigned where (self < n);
constexpr unsigned bound = 8u;

// SPEC: CLASS-008, CLASS-009
// The members of a class state memberships over their own parameters, whatever
// their object holds.
struct Table {
    unsigned width;

    verified unsigned within(const unsigned n, const Index<n> i) const
        ensures (result < n)
    {
        return i;
    }

    verified auto clipped(const unsigned n, const unsigned i) const -> Index<n>
        expects (n > 0u)
    {
        return i < n ? i : n - 1u;
    }

    verified void widen(const unsigned n, const Index<n> i)
        expects (n <= 100u)
        ensures (width == i + 1u && width <= n)
    {
        width = i + 1u;
    }

    verified static unsigned placed(const unsigned n, const Index<n> i, const Index<i + 1u> j)
        ensures (result <= i && result < n)
    {
        return j;
    }

    verified Table(const unsigned n, const Index<n> i)
        ensures (width < n) : width(i) {}
};

verified unsigned members()
    ensures (result < 20u)
{
    Table table(9u, 4u);
    table.widen(10u, 6u);
    return table.within(5u, 3u) + table.clipped(6u, 40u) + Table::placed(4u, 3u, 2u);
}

// SPEC: R.16
// A default argument belongs to the call relying on it, which owes the
// membership for it as for an argument it writes.
verified unsigned defaulted(const unsigned n = 7u, const Index<n> i = 5u, const bool last = bound < 9u)
    ensures (result < n)
{
    return last ? i : 0u * i;
}

verified unsigned relying()
    ensures (result < 14u)
{
    return defaulted() + defaulted(6u) % 7u;
}

// The nearest family C++'s lookup finds, a qualified one where it is written.
namespace outer {
type Index(unsigned n) = unsigned where (self <= n);

verified unsigned nearest(const unsigned n, const Index<n> i)
    ensures (result <= n)
{
    return i;
}

verified unsigned farthest(const unsigned n, const Index<n> i)
    ensures (result < n)
{
    return i;
}

namespace inner {
type Index(unsigned n) = unsigned where (self > n);

verified unsigned above(const unsigned n, const Index<n> i)
    ensures (result > n)
{
    return i;
}

verified unsigned enclosing(const unsigned n, const outer::Index<n> i)
    ensures (result <= n)
{
    return i;
}
} // namespace inner

inline namespace current {
type Span(unsigned n) = unsigned where (self < n + 1u);
}
} // namespace outer
namespace other {
type Span(unsigned n) = unsigned where (self > n);
}

verified unsigned reached(const unsigned n, const outer::Span<n> i)
    expects (n < 100u)
    ensures (result <= n)
{
    return i;
}

law spelled(unsigned n, Index<n> i, outer::Index<n> j, outer::inner::Index<n> k)
    proves (i<n && j <= n && k> n);

verified unsigned called()
    ensures (result <= 16u)
{
    return outer::nearest(4u, 4u) + outer::farthest(4u, 3u) + outer::inner::enclosing(5u, 5u) +
           (outer::inner::above(2u, 4u) == 4u ? 4u : 0u) * 0u + reached(4u, 4u);
}

// A name an index spells is looked up where the type is written, before any
// later parameter is declared, and before the parameter's own name is.
verified unsigned past_the_later(const Index<bound> i, const unsigned bound)
    ensures (result < 8u)
{
    return i + 0u * bound;
}

verified unsigned past_itself(const unsigned n, const Index<bound + n> bound)
    expects (n < 10u)
    ensures (result < 8u + n)
{
    return bound;
}

law later(Index<bound> i, unsigned bound)
    proves (i < 8u);

int main() {
    std::printf("%u %u %u\n", members(), relying(), called());
    std::printf("%u %u\n", past_the_later(7u, 1u), past_itself(3u, 10u));
    return 0;
}
