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
    proves (forall (unsigned n, @Seq<Below<bound(n)>> s) { size(s) > 0 -> at(s, 0) < n + 2u });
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
    return bound(3u) != 5u || combine(2u, 7u) != 5u || low(258u) != 2u || select_limit(false, 0u) != 1u;
}
