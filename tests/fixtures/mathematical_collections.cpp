// SPEC: CXXTYPE-004 to CXXTYPE-006, CXXTYPE-012, CXXTYPE-013, INDUCT-001.
// Source-to-checker regressions for collection observations and the natural
// induction guard under another binder. The entire fixture erases to main.
law sequence_size_is_natural(@Seq<int> s)
    proves (size(s) >= 0);

law sequence_read_is_reflexive(@Seq<int> s, @N i)
    expects (i < size(s))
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
