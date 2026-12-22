// A set is refuted by the keys it holds, and by holding no other (SPEC.md
// CEX-001, CXXTYPE-016): a subset need not be the whole set.
law subset_is_equal(@Set<@Z> a, @Set<@Z> b)
    proves (forall (@Z k) { contains(a, k) ==> contains(b, k) } ==> Eq<@Set<@Z>>(a, b));

int main() {
    return 0;
}
