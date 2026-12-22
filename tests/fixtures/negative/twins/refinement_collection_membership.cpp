// The refused twin of fixtures/refinement_collection_membership.cpp
// (tests/negative/refused_twins.sh): the same program, except that
// `valid_mapped_value` claims of a mapped `Tiny` what its predicate does not
// give.
type Small = unsigned where (self < 10u);
type Tiny = Small where (self < 4u);

law refined_eq(Small a)
    proves (Eq<Small>(a, a));
law refined_eq_at_base(unsigned a)
    expects (a < 4u)
    proves (Eq<Tiny>(a, a));
law refined_equality_guard(unsigned a)
    proves (a < 10u ==> Eq<Small>(a, a));
law valid_key_query(@Set<Small> s, Small k)
    proves (contains(s, k) == contains(s, k));
law valid_mapped_value(@Map<Small, Tiny> m, Small k)
    expects (contains(m, k))
    proves (at(m, k) < 3u);
law valid_sequence_value(@Seq<Small> s, @N i)
    expects (i < size(s))
    proves (at(s, i) < 10u);

int main() {
    return 0;
}
