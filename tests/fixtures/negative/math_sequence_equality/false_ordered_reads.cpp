// SCHEMA-060, CXXTYPE-016. Reads that are ordered at every index are not equal:
// `{0}` and `{1}`.
law false_ordered_reads(@Seq<@N> s, @Seq<@N> t)
    expects (n : size(s) == size(t), h : forall(@N i){i < size(s) && i < size(t) ==> s[i] <= t[i]})
    proves (s == t);
