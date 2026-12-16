// SPEC: CXXTYPE-006, CXXTYPE-016
// The refused counterparts of `collection_laws.cpp`: each claim is false of some
// collections its premises allow.
law subset_is_equal(@Set<@Z> a, @Set<@Z> b)
    proves (forall (@Z k) { contains(a, k) -> contains(b, k) } -> Eq<@Set<@Z>>(a, b));

law prefix_is_equal(@Seq<int> a, @Seq<int> b)
    expects (size(a) <= size(b))
    proves (forall (@N i) { i < size(a) -> at(a, i) == at(b, i) } -> Eq<@Seq<int>>(a, b));

law same_keys_are_equal(@Map<@Z, int> a, @Map<@Z, int> b)
    proves (forall (@Z k) { contains(a, k) == contains(b, k) } -> Eq<@Map<@Z, int>>(a, b));

law another_index(@Seq<int> a, @Seq<int> b, @N i, @N j)
    proves ((Eq<@Seq<int>>(a, b) && i < size(a) && j < size(a)) -> at(a, i) == at(b, j));

int main() {
    return 0;
}
