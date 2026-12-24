// A refinement written as a template argument of an explicit instantiation is
// its base type there, where nothing charges its predicate, so each form of the
// name is refused, by an alias too.
type Positive = unsigned where (self > 0u);
using Kept = Positive;

template <class T>
verified T plain(T x)
    ensures (result == x)
{
    return x;
}

template <class T>
verified T parenthesized(T x)
    ensures (result == x)
{
    return x;
}

template <class T>
verified T overloaded(T x)
    ensures (result == x)
{
    return x;
}

template <class T>
verified T overloaded(T x, T y)
    ensures (result == x)
{
    return x;
}

namespace numbers {
template <class T>
verified T qualified(T x)
    ensures (result == x)
{
    return x;
}
} // namespace numbers

template Positive plain<Positive>(Positive);
template Positive(parenthesized<Positive>)(Positive);
template Kept overloaded<Kept>(Kept);
template unsigned overloaded<Positive>(unsigned, unsigned);
template unsigned(::numbers::qualified<Positive>)(unsigned);

int main() {
    return 0;
}
