// SPEC: REFINE-015, CXXTYPE-006, CXXTYPE-015.
type Below(unsigned limit) = unsigned where (self < limit);
law wrong_key(@Map<Below<5u>, Below<10u>> m)
    proves (contains(m, 6u) == contains(m, 6u));
law wrong_value(@Map<Below<5u>, Below<10u>> m)
    expects (contains(m, 1u))
    proves (at(m, 1u) < 5u);
law wrong_set(@Set<Below<7u>> s)
    proves (contains(s, 7u) == contains(s, 7u));
law outside(@Map<@N, @Seq<Below<6u>>> m)
    expects (contains(m, 0))
    proves (at(at(m, 0), 0) < 6u);
law wrong_eq(@Seq<Below<10u>> s)
    proves (Eq<@Seq<Below<5u>>>(s, s));
law wrong_nested(@Map<Below<5u>, @Seq<Below<10u>>> m)
    expects (contains(m, 1u) && size(at(m, 1u)) > 0)
    proves (at(at(m, 1u), 0) < 5u);
law wrong_quantified()
    proves (forall (@Seq<Below<10u>> s) { size(s) > 0 ==> at(s, 0) < 5u });
law wrong_exists(@Seq<Below<10u>> s)
    proves (exists (@Seq<Below<5u>> t) { Eq<@Seq<Below<10u>>>(s, t) });
struct Item {
    unsigned value;
};
type Within(unsigned n) = Item where (self.value < n);
namespace higher {
type Within(unsigned n) = Item where (self.value > n);
}
law wrong_namespace(@Map<Within<5u>, higher::Within<8u>> m, Within<5u> i)
    expects (contains(m, i))
    proves (at(m, i).value < 8u);
// SPEC: DEP-006, DEP-007, CXXTYPE-006, CXXTYPE-015, CXXTYPE-016.
law wrong_bound_key(unsigned n, @Set<Below<n>> s)
    proves (contains(s, n) == contains(s, n));
law wrong_bound_value(unsigned k, unsigned n, @Map<Below<k>, Below<n>> m, unsigned i)
    expects (i < k && contains(m, i))
    proves (at(m, i) < k);
law wrong_bound_eq(unsigned n, unsigned k, @Seq<Below<n>> s)
    proves (Eq<@Seq<Below<k>>>(s, s));
law shadowed(unsigned n, @Seq<Below<n>> s)
    proves (forall (unsigned n, @N i) { i < size(s) ==> at(s, i) < n });
law wrong_bound_exists(unsigned n, unsigned k, @Seq<Below<n>> s)
    proves (exists (@Seq<Below<k>> t) { Eq<@Seq<Below<n>>>(s, t) });
int main() {
    return 0;
}
