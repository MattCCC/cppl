// SPEC: DEP-006, DEP-007, DEP-009, PURE-005, PURE-007, CXXTYPE-015.
// A call inside a proof-only component type executes no runtime code.
type Below(unsigned limit) = unsigned where (self < limit);

pure unsigned bound(unsigned n) {
    return n + 2u;
}
pure unsigned bound(unsigned a, unsigned b) {
    return a - b;
}
pure unsigned combine(unsigned a, unsigned b) {
    return bound(b, a);
}
pure unsigned identity(unsigned x) {
    return x;
}
pure unsigned first(unsigned x, unsigned) {
    return x;
}
pure unsigned low(unsigned x) {
    return static_cast<unsigned char>(x);
}
pure unsigned select_limit(bool take, unsigned x) {
    return take ? x : 1u;
}
// SPEC: PURE-008, CLASS-012. A contract on one overload does not
// guard the other. The discarded operand is never evaluated.
verified pure constexpr unsigned limit(unsigned x)
    expects (x > 5u)
    ensures (result == x)
{
    return x;
}
verified pure constexpr unsigned limit(unsigned x, unsigned step)
    ensures (result == x + step)
{
    return x + step;
}
struct Limits {
    pure static unsigned next(unsigned x) {
        return x + 1u;
    }
};
verified unsigned skipped(Below<false ? limit(1u) : 4u> x)
    ensures (result < 4u)
{
    return x;
}
template <typename T> constexpr unsigned offset(T x) {
    return x + 1u;
}
constexpr unsigned choose(unsigned n) {
    return n < 5u ? n : limit(n);
}
verified unsigned ordinary_template(Below<offset(3u)> x)
    ensures (result < 4u)
{
    return x;
}
verified unsigned selected_path(Below<choose(3u)> x)
    ensures (result < 3u)
{
    return x;
}
law static_limit(unsigned n, @Seq<Below<Limits::next(n)>> s)
    expects (size(s) > 0)
    proves (at(s, 0) < n + 1u);
law verified_limit(unsigned n, @Seq<Below<limit(n, 3u)>> s)
    expects (size(s) > 0)
    proves (at(s, 0) < n + 3u);
law overloaded_limit(@Seq<Below<limit(1u, 3u)>> s)
    expects (size(s) > 0)
    proves (at(s, 0) < 4u);
law skipped_limit(@Seq<Below<false ? limit(1u) : 4u>> s)
    expects (size(s) > 0)
    proves (at(s, 0) < 4u);

law simple(unsigned n, @Seq<Below<bound(n)>> s)
    expects (size(s) > 0)
    proves (at(s, 0) < n + 2u);
law reordered(unsigned a, unsigned b, @Map<unsigned, Below<combine(a, b)>> m)
    expects (contains(m, 1u))
    proves (at(m, 1u) < b - a);
law nested(unsigned n, @Seq<Below<identity(bound(n))>> s)
    expects (size(s) > 0)
    proves (at(s, 0) < n + 2u);
law quantified()
    proves (forall (unsigned n, @Seq<Below<bound(n)>> s) { size(s) > 0 ==> at(s, 0) < n + 2u });
law conditional(bool take, unsigned n, @Seq<Below<select_limit(take, n)>> s)
    expects (size(s) > 0)
    proves (at(s, 0) < (take ? n : 1u));
law explicit_conversion(unsigned n, @Seq<Below<low(n)>> s)
    expects (size(s) > 0)
    proves (at(s, 0) < static_cast<unsigned char>(n));
law total_unused(unsigned n, @Seq<Below<first(n, n + 1u)>> s)
    expects (size(s) > 0)
    proves (at(s, 0) < n);
law same_type(unsigned n, @Seq<Below<identity(n)>> s)
    proves (Eq<@Seq<Below<n>>>(s, s));

int main() {
    if (ordinary_template(3u) != 3u || selected_path(2u) != 2u)
        return 1;
    if (skipped(3u) != 3u || limit(6u) != 6u || limit(1u, 3u) != 4u || Limits::next(3u) != 4u)
        return 1;
    return bound(3u) != 5u || combine(2u, 7u) != 5u || low(258u) != 2u || select_limit(false, 0u) != 1u;
}
