// SCHEMA-060, CXXTYPE-016. The reads of `s` are those of `r`, not of `t`.
law false_other_reads(@Type T, @Seq<T> r, @Seq<T> s, @Seq<T> t)
    expects (n : size(s) == size(t), h : forall(@N i){i < size(s) && i < size(r) ==> s[i] == r[i]})
    proves (s == t);
