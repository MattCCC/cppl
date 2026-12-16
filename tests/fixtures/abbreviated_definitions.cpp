// SPEC: TEMPLATE-001, TEMPLATE-002, CONTRACT-005
// A function whose parameter is declared `auto` is declared verified and
// defined apart: at namespace scope, beside a template header, as a member of a
// class and as a member of a class template. The type-constraint of such a
// parameter may name a parameter written before it.

template <typename T, typename U>
concept Fits = sizeof(T) == sizeof(U);

verified unsigned kept(auto x)
    ensures (result == x);

unsigned kept(auto given) {
    return given;
}

template <unsigned Limit>
verified unsigned clamped(auto at)
    expects (Limit != 0u)
    ensures (result < Limit);

template <unsigned Bound>
unsigned clamped(auto at) {
    return at < Bound ? at : Bound - 1u;
}

struct Tally {
    unsigned count;

    verified bool holds(auto expected) const
        ensures (result == (count == expected));

    verified bool holds(auto expected, unsigned slack) const
        ensures (result == (count == expected || slack == 0u));
};

bool Tally::holds(auto expected) const {
    return count == expected;
}

bool Tally::holds(auto expected, unsigned slack) const {
    return count == expected || slack == 0u;
}

template <typename T>
struct Cell {
    T value;

    verified bool below(const auto& limit) const
        ensures (result == (value < limit));
};

template <typename U>
bool Cell<U>::below(const auto& limit) const {
    return value < limit;
}

verified bool ordered(unsigned low, Fits<decltype(low)> auto high)
    ensures (result == (low <= high))
{
    return low <= high;
}

verified unsigned larger(auto a, const Fits<decltype(a)> auto& b)
    requires(sizeof(a) == 4 || sizeof(a) == 8)
    ensures (result >= a && result >= b);

unsigned larger(auto first, const Fits<decltype(first)> auto& second)
    requires(sizeof(first) == 4 || sizeof(first) == 8)
{
    return first < second ? second : first;
}

// The constraint still says which arguments the function takes.
template <typename A, typename B>
concept Ordered = requires(A a, B b) { ordered(a, b); };
static_assert(Ordered<unsigned, unsigned>);
static_assert(!Ordered<unsigned, unsigned char>);

verified unsigned through_kept(unsigned x)
    ensures (result == x)
{
    return kept(x);
}

verified unsigned through_clamped(unsigned x)
    ensures (result < 8u)
{
    return clamped<8u>(x);
}

verified bool through_holds(unsigned x)
    ensures (result)
{
    const Tally tally{x};
    const bool exact = tally.holds(x);
    const bool near = tally.holds(x, 1u);
    return exact && near;
}

verified bool through_below(unsigned x, unsigned limit)
    ensures (result == (x < limit))
{
    const Cell<unsigned> cell{x};
    return cell.below(limit);
}

verified bool through_ordered(unsigned a, unsigned b)
    ensures (result == (a <= b))
{
    return ordered(a, b);
}

verified unsigned through_larger(unsigned a, unsigned b)
    ensures (result >= a && result >= b)
{
    return larger(a, b);
}

int main() {
    const bool calls = through_kept(3u) == 3u && through_clamped(9u) == 7u && through_holds(6u);
    return calls && through_below(4u, 5u) && through_ordered(2u, 5u) && through_larger(2u, 5u) == 5u ? 0 : 1;
}
