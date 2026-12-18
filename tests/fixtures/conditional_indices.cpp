// SPEC: DEP-001, DEP-002, DEP-003, DEP-005, DEP-006, DEP-007,
// REFINE-001, REFINE-003, REFINE-004, REFINE-007, REFINE-008, REFINE-011,
// REFINE-014, REFINE-015, REFINE-016, REFINE-027, REFINE-028, REFINE-038.
// The bound is stated once in a type. The proof of membership can come
// from an enclosing binder, a result contract, or the branch of a pure call.
pure unsigned capped(unsigned x) {
    if (x <= 10u)
        return x;
    return 10u;
}
type AtMost(unsigned n) = unsigned where (self <= n);
type Small = unsigned where (self <= 10u);
type Within(Small n) = unsigned where (self <= n);
type Upper = unsigned where (self <= 100u);
type Ten = Upper where (self <= 10u);
law bound(unsigned n, AtMost<capped(n)> i)
    proves (i <= 10u);
law ranged(unsigned n)
    proves (forall (AtMost<capped(n)> i) { i <= 10u });
law equal(unsigned n, AtMost<capped(n)> i)
    proves (Eq<AtMost<capped(n)>>(i, i));
law refined(unsigned n)
    proves (Eq<Within<capped(n)>>(0u, 0u));
law witness(unsigned n)
    proves (exists (AtMost<capped(n)> i) { i == 0u });
verified auto slot(const unsigned n) -> AtMost<capped(n)> {
    return capped(n);
}
verified Small by_call(const unsigned n) {
    return slot(n);
}
verified unsigned read(const unsigned n, const AtMost<capped(n)> index)
    ensures (result <= 10u)
{
    return index;
}
verified Small at_zero(unsigned n) {
    return read(n, 0u);
}
verified Ten chained(const unsigned n) {
    return capped(n);
}

type Stable = unsigned where (capped(self) == self);
type Even = unsigned where ((self & 1u) == 0u);
verified Even clear_low(unsigned x) {
    return x & ~1u;
}
verified Small shrink(Stable x) {
    return x;
}
verified Stable expand(Small x) {
    return x;
}
verified Upper widen(Ten x) {
    return x;
}
verified Small same_value(Small x) {
    return x;
}
verified unsigned unrefined(Small x)
    ensures (result <= 10u)
{
    return x;
}
verified unsigned constrained(const unsigned n, const AtMost<(n > 10u ? 10u : n)> i)
    expects (n > 0u)
    ensures (result <= 10u)
{
    return i;
}

law pair(unsigned n, unsigned i)
    expects (n > 0u && i <= (n > 10u ? 10u : n))
    proves (i <= 10u);
law scoped(unsigned n)
    proves (forall(unsigned m) { forall (AtMost<capped(m)> i) { i <= 10u } });
law over_two(unsigned n, unsigned m, AtMost<capped(n)> i, AtMost<capped(m)> j)
    proves (i + j <= 20u);

int main() {
    // SPEC: REFINE-027, REFINE-038. An ordinary caller can violate the
    // entry predicate. The contract supplies no guarantee for that call.
    if (same_value(400u) != 400u)
        return 1;
    return by_call(18u) == 10u && at_zero(99u) == 0u && read(3u, 2u) == 2u && unrefined(10u) == 10u &&
                   constrained(15u, 7u) == 7u && clear_low(7u) == 6u && shrink(expand(3u)) == 3u &&
                   widen(chained(42u)) == 10u
               ? 0
               : 2;
}
