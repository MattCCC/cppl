// SCHEMA-060, CXXTYPE-016. The sizes of `s` and `r` are equal, that of `t` is not
// stated.
law false_other_sizes(@Type T, @Seq<T> r, @Seq<T> s, @Seq<T> t)
    expects (n : size(s) == size(r), h : forall(@N i){i < size(s) && i < size(t) ==> s[i] == t[i]})
    proves (s == t);
