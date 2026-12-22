// SPEC: CXXTYPE-006, CXXTYPE-015, CXXTYPE-016, FORALL-001
// Laws that follow from the observations of collections only once the quantified
// equalities in scope are read at the terms the claim names: equality of
// sequences, sets and maps is symmetric and transitive, equal collections answer
// equally, and containment composes. Nothing of this reaches the program.
law set_symmetric(@Set<@Z> a, @Set<@Z> b)
    proves (Eq<@Set<@Z>>(a, b) ==> Eq<@Set<@Z>>(b, a));

law set_transitive(@Set<@Z> a, @Set<@Z> b, @Set<@Z> c)
    proves ((Eq<@Set<@Z>>(a, b) && Eq<@Set<@Z>>(b, c)) ==> Eq<@Set<@Z>>(a, c));

law membership_follows(@Set<@Z> a, @Set<@Z> b, @Z k)
    proves ((Eq<@Set<@Z>>(a, b) && contains(a, k)) ==> contains(b, k));

law containment_composes(@Set<@Z> a, @Set<@Z> b, @Set<@Z> c)
    proves ((forall (@Z k) { contains(a, k) ==> contains(b, k) } && forall (@Z k) { contains(b, k) ==> contains(c, k) }) ==>
            forall (@Z k) { contains(a, k) ==> contains(c, k) });

law sequence_symmetric(@Seq<int> a, @Seq<int> b)
    proves (Eq<@Seq<int>>(a, b) ==> Eq<@Seq<int>>(b, a));

law sequence_transitive(@Seq<@Z> a, @Seq<@Z> b, @Seq<@Z> c)
    proves ((Eq<@Seq<@Z>>(a, b) && Eq<@Seq<@Z>>(b, c)) ==> Eq<@Seq<@Z>>(a, c));

law element_follows(@Seq<int> a, @Seq<int> b, @N i)
    proves ((Eq<@Seq<int>>(a, b) && i < size(a)) ==> at(a, i) == at(b, i));

// SPEC: FORALL-001, CXXTYPE-006, PROOF-002. The point at size(xs)
// distinguishes the two extended sequences, including when xs is empty.
law appended_value(@Seq<@Z> xs, @Z x, @Z y)
    proves ((forall (@N j) {
        j < size(xs) + @N(1) ==> (j < size(xs) ? at(xs, j) : x) == (j < size(xs) ? at(xs, j) : y)
    }) <==> (x == y));

law appended_value_at_boundary(@Seq<@Z> xs, @Z x, @Z y)
    expects (forall (@N j) {
        j < size(xs) + @N(1) ==> (j == size(xs) ? x : at(xs, j)) == (j == size(xs) ? y : at(xs, j))
    })
    proves (x == y);

law map_symmetric(@Map<@Z, int> a, @Map<@Z, int> b)
    proves (Eq<@Map<@Z, int>>(a, b) ==> Eq<@Map<@Z, int>>(b, a));

law value_follows(@Map<@Z, int> a, @Map<@Z, int> b, @Z k)
    proves ((Eq<@Map<@Z, int>>(a, b) && contains(a, k)) ==> at(a, k) == at(b, k));

law equal_keys_answer_equally(@Set<@Set<@Z>> s, @Set<@Z> x, @Set<@Z> y)
    proves ((Eq<@Set<@Z>>(x, y) && contains(s, x)) ==> contains(s, y));

// A lookup must respect source equality even when its key has no
// machine representation. Presence at x suffices for the read at y.
law equal_keys_select_equal_values(@Map<@Set<@Z>, int> m, @Set<@Z> x, @Set<@Z> y)
    proves ((Eq<@Set<@Z>>(x, y) && contains(m, x)) ==> at(m, x) == at(m, y));

law equal_sequences_select_equal_values(@Map<@Seq<int>, int> m, @Seq<int> x, @Seq<int> y)
    proves ((Eq<@Seq<int>>(x, y) && contains(m, x)) ==> at(m, x) == at(m, y));

int main() {
    return 0;
}
