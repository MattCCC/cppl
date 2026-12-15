// The refused twin of fixtures/mathematical_collections.cpp
// (tests/negative/refused_twins.sh): the same program, except that
// `sequence_read_is_reflexive` does not suppose that `i` is within the length
// of `s`, so the element it reads twice need not be there.
law sequence_size_is_natural(@Seq<int> s)
    proves (size(s) >= 0);

law sequence_read_is_reflexive(@Seq<int> s, @N i)
    proves (at(s, i) == at(s, i));

law set_query_is_reflexive(@Set<@Z> s, @Z k)
    proves (contains(s, k) == contains(s, k));

law map_read_is_reflexive(@Map<@N, int> m)
    expects (contains(m, 0))
    proves (at(m, 0) == at(m, 0));

law nested_key(@Map<@Seq<int>, int> m, @Seq<int> k)
    expects (contains(m, k))
    proves (at(m, k) == at(m, k));

proof natural_induction_with_later_parameter(@N n, @N m)
    proves (@Z(n) + @Z(m) == @Z(m) + @Z(n))
{
    induction n;
}

int main() {
    return 0;
}
