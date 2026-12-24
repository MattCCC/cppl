// Mathematical sequences, sets and maps: finite, equal when they hold the same,
// and saying nothing outside the length of a sequence or at an absent key.
//
// SPEC: CXXTYPE-006, CXXTYPE-015, CXXTYPE-016, FORALL-001, EXISTS-001

namespace collections {

law true_size_is_not_negative(@Seq<int> s)
    proves (size(s) >= 0);

law false_every_sequence_has_an_element(@Seq<int> s)
    proves (size(s) >= 1);

law false_some_sequence_is_longest(@Seq<int> s)
    proves (size(s) < 1000);

law true_reads_inside(@Seq<@Z> s, @N i)
    expects (i < size(s))
    proves (at(s, i) == at(s, i));

// Reading at the length itself is outside.
law false_reads_at_the_length(@Seq<@Z> s, @N i)
    expects (i <= size(s))
    proves (at(s, i) == at(s, i));

law false_equal_lengths_are_equal_sequences(@Seq<@Z> a, @Seq<@Z> b)
    expects (size(a) == size(b))
    proves (Eq<@Seq<@Z>>(a, b));

law true_equal_sequences_have_equal_lengths(@Seq<@Z> a, @Seq<@Z> b)
    expects (Eq<@Seq<@Z>>(a, b))
    proves (size(a) == size(b));

law true_same_elements_are_the_same_sequence(@Seq<@Z> a, @Seq<@Z> b)
    expects (size(a) == size(b))
    expects (forall (@N i) { i < size(a) ==> at(a, i) == at(b, i) })
    proves (Eq<@Seq<@Z>>(a, b));

// One index short: the last elements may differ.
law false_all_but_the_last_agree(@Seq<@Z> a, @Seq<@Z> b)
    expects (size(a) == size(b))
    expects (forall (@N i) { i + 1 < size(a) ==> at(a, i) == at(b, i) })
    proves (Eq<@Seq<@Z>>(a, b));

law true_all_but_the_last_agree_and_the_last(@Seq<@Z> a, @Seq<@Z> b, @N last)
    expects (size(a) == size(b) && last + 1 == size(a))
    expects (forall (@N i) { i < last ==> at(a, i) == at(b, i) })
    expects (at(a, last) == at(b, last))
    proves (Eq<@Seq<@Z>>(a, b));

law false_two_places_hold_two_values(@Seq<@Z> s, @N i, @N j)
    expects (i < size(s) && j < size(s) && i != j)
    proves (at(s, i) != at(s, j));

law true_two_values_stand_at_two_places(@Seq<@Z> s, @N i, @N j)
    expects (i < size(s) && j < size(s) && at(s, i) != at(s, j))
    proves (i != j);

law true_same_members_are_the_same_set(@Set<@Z> a, @Set<@Z> b)
    expects (forall (@Z x) { contains(a, x) <==> contains(b, x) })
    proves (Eq<@Set<@Z>>(a, b));

law false_subset_is_the_same_set(@Set<@Z> a, @Set<@Z> b)
    expects (forall (@Z x) { contains(a, x) ==> contains(b, x) })
    proves (Eq<@Set<@Z>>(a, b));

law false_two_sets_share_a_member(@Set<@Z> a, @Set<@Z> b)
    proves (exists (@Z x) { contains(a, x) && contains(b, x) });

// A finite set leaves some number out, whatever it is.
law true_a_set_leaves_something_out(@Set<@Z> a)
    proves (exists (@Z x) { !contains(a, x) });

law false_a_set_holds_something(@Set<@Z> a)
    proves (exists (@Z x) { contains(a, x) });

law true_present_key_has_a_value(@Map<@Z, int> m, @Z k)
    expects (contains(m, k))
    proves (at(m, k) == at(m, k));

law false_absent_key_has_a_value(@Map<@Z, int> m, @Z k)
    proves (at(m, k) == at(m, k));

law false_same_keys_are_the_same_map(@Map<@Z, int> a, @Map<@Z, int> b)
    expects (forall (@Z k) { contains(a, k) <==> contains(b, k) })
    proves (Eq<@Map<@Z, int>>(a, b));

law true_same_keys_and_values_are_the_same_map(@Map<@Z, int> a, @Map<@Z, int> b)
    expects (forall (@Z k) { contains(a, k) <==> contains(b, k) })
    expects (forall (@Z k) { contains(a, k) ==> at(a, k) == at(b, k) })
    proves (Eq<@Map<@Z, int>>(a, b));

law false_two_keys_have_two_values(@Map<@Z, int> m, @Z k, @Z l)
    expects (contains(m, k) && contains(m, l) && k != l)
    proves (at(m, k) != at(m, l));

} // namespace collections
