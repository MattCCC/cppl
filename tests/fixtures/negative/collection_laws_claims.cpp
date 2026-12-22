// SPEC: CXXTYPE-006, CXXTYPE-016
// The refused counterparts of `collection_laws.cpp`: each claim is false of some
// collections its premises allow.
law subset_is_equal(@Set<@Z> a, @Set<@Z> b)
    proves (forall (@Z k) { contains(a, k) ==> contains(b, k) } ==> Eq<@Set<@Z>>(a, b));

law prefix_is_equal(@Seq<int> a, @Seq<int> b)
    expects (size(a) <= size(b))
    proves (forall (@N i) { i < size(a) ==> at(a, i) == at(b, i) } ==> Eq<@Seq<int>>(a, b));

law same_keys_are_equal(@Map<@Z, int> a, @Map<@Z, int> b)
    proves (forall (@Z k) { contains(a, k) == contains(b, k) } ==> Eq<@Map<@Z, int>>(a, b));

law another_index(@Seq<int> a, @Seq<int> b, @N i, @N j)
    proves ((Eq<@Seq<int>>(a, b) && i < size(a) && j < size(a)) ==> at(a, i) == at(b, j));

// SPEC: FORALL-001, CXXTYPE-006. The interval ends before the new value.
law unseen_boundary(@Seq<@Z> xs, @Z x, @Z y)
    expects (forall (@N j) {
        j < size(xs) ==> (j < size(xs) ? at(xs, j) : x) == (j < size(xs) ? at(xs, j) : y)
    })
    proves (x == y);

law any_present_keys_agree(@Map<@Set<@Z>, int> m, @Set<@Z> x, @Set<@Z> y)
    proves ((contains(m, y) && contains(m, x)) ==> at(m, x) == at(m, y));

law length_identifies_sequence(@Map<@Seq<int>, int> m, @Seq<int> x, @Seq<int> y)
    proves ((size(x) == size(y) && contains(m, x) && contains(m, y)) ==> at(m, x) == at(m, y));

int main() {
    return 0;
}
